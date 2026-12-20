#!/usr/bin/env python3
from __future__ import annotations

import asyncio
import hashlib
import hmac
import json
import signal
import struct
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import aiohttp
from mnemonic import Mnemonic

try:
    import coincurve as _cc
    HAS_COINCURVE = True
except ImportError:
    HAS_COINCURVE = False

try:
    from Crypto.Hash import keccak as _keccak
    HAS_KECCAK = True
except ImportError:
    HAS_KECCAK = False

try:
    from nacl.signing import SigningKey as _SigningKey
    HAS_NACL = True
except ImportError:
    HAS_NACL = False

WORD_COUNT = 12
PASSPHRASE = ""
CHAINS = ("btc", "evm", "sol")
CHECK_TXS = True
CONCURRENCY = 4
REQUEST_TIMEOUT = 10.0
MAX_RETRIES = 3
CYCLE_DELAY = 0.5
FINDS_FILE = Path("finds.txt")

WORD_STRENGTH = {12: 128, 15: 160, 18: 192, 21: 224, 24: 256}
SECP256K1_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
FIELD_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

B58_ALPHABET = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
BECH32_CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l"
BECH32_GEN = (0x3B6A57B2, 0x26508E6D, 0x1EA119FA, 0x3D4233DD, 0x2A1462B3)


@dataclass(frozen=True)
class BtcEndpoint:
    name: str
    url: str
    kind: str


@dataclass(frozen=True)
class DerivedAddress:
    chain: str
    label: str
    path: str
    address: str


@dataclass(frozen=True)
class BalanceResult:
    derived: DerivedAddress
    balance: Optional[str]
    has_balance: bool
    tx_count: Optional[int]
    error: Optional[str] = None


PUBLIC_ENDPOINTS: Dict[str, List[Any]] = {
    "btc": [
        BtcEndpoint("blockstream", "https://blockstream.info/api/address/{address}", "esplora"),
        BtcEndpoint("mempool", "https://mempool.space/api/address/{address}", "esplora"),
        BtcEndpoint("blockcypher", "https://api.blockcypher.com/v1/btc/main/addrs/{address}/balance", "blockcypher"),
    ],
    "evm": [
        "https://ethereum-rpc.publicnode.com",
        "https://eth.drpc.org",
    ],
    "sol": [
        "https://api.mainnet-beta.solana.com",
        "https://solana-rpc.publicnode.com",
    ],
}


def _b58encode(data: bytes) -> str:
    n = int.from_bytes(data, "big")
    out: List[int] = []
    while n:
        n, rem = divmod(n, 58)
        out.append(B58_ALPHABET[rem])
    for b in data:
        if b == 0:
            out.append(B58_ALPHABET[0])
        else:
            break
    return bytes(reversed(out)).decode("ascii")


def _checksum(payload: bytes) -> bytes:
    return hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]


def _hash160(data: bytes) -> bytes:
    return hashlib.new("ripemd160", hashlib.sha256(data).digest()).digest()


def _point_add(
    p: Optional[Tuple[int, int]], q: Optional[Tuple[int, int]]
) -> Optional[Tuple[int, int]]:
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0]:
        if p[1] != q[1]:
            return None
        m = (3 * p[0] * p[0] * pow(2 * p[1], FIELD_P - 2, FIELD_P)) % FIELD_P
    else:
        m = ((q[1] - p[1]) * pow(q[0] - p[0], FIELD_P - 2, FIELD_P)) % FIELD_P
    x = (m * m - p[0] - q[0]) % FIELD_P
    y = (m * (p[0] - x) - p[1]) % FIELD_P
    return (x, y)


def _point_mul(k: int, p: Tuple[int, int]) -> Optional[Tuple[int, int]]:
    acc: Optional[Tuple[int, int]] = None
    cur: Optional[Tuple[int, int]] = p
    while k:
        if k & 1:
            acc = _point_add(acc, cur)
        cur = _point_add(cur, cur)
        k >>= 1
    return acc


def _pubkey_bytes(privkey: bytes, compressed: bool = True) -> bytes:
    if HAS_COINCURVE:
        return _cc.PublicKey.from_secret(privkey).format(compressed=compressed)
    pt = _point_mul(int.from_bytes(privkey, "big"), (GX, GY))
    if pt is None:
        raise ValueError("Invalid secp256k1 private key")
    if compressed:
        prefix = b"\x02" if pt[1] % 2 == 0 else b"\x03"
        return prefix + pt[0].to_bytes(32, "big")
    return b"\x04" + pt[0].to_bytes(32, "big") + pt[1].to_bytes(32, "big")


def _parse_path(path: str) -> List[int]:
    parts = [p.strip() for p in path.split("/") if p.strip()]
    if parts and parts[0].lower() == "m":
        parts = parts[1:]
    indices: List[int] = []
    for p in parts:
        hardened = p.endswith(("'", "h", "H"))
        val = int(p[:-1] if hardened else p)
        indices.append((0x80000000 | val) if hardened else val)
    return indices


def _derive_secp256k1(seed: bytes, path: str) -> bytes:
    raw = hmac.new(b"Bitcoin seed", seed, hashlib.sha512).digest()
    k, c = raw[:32], raw[32:]
    for idx in _parse_path(path):
        data = (b"\x00" + k if idx & 0x80000000 else _pubkey_bytes(k, True)) + struct.pack(">I", idx)
        child = hmac.new(c, data, hashlib.sha512).digest()
        il, c = child[:32], child[32:]
        k_int = (int.from_bytes(il, "big") + int.from_bytes(k, "big")) % SECP256K1_N
        if k_int == 0:
            raise ValueError("Derived zero private key")
        k = k_int.to_bytes(32, "big")
    return k


def _derive_ed25519(seed: bytes, path: str) -> bytes:
    raw = hmac.new(b"ed25519 seed", seed, hashlib.sha512).digest()
    k, c = raw[:32], raw[32:]
    for idx in _parse_path(path):
        if not (idx & 0x80000000):
            raise ValueError("Ed25519 derivation requires hardened indices")
        child = hmac.new(c, b"\x00" + k + struct.pack(">I", idx), hashlib.sha512).digest()
        k, c = child[:32], child[32:]
    return k


def _p2pkh(pubkey: bytes) -> str:
    payload = b"\x00" + _hash160(pubkey)
    return _b58encode(payload + _checksum(payload))


def _p2sh(pubkey_hash: bytes) -> str:
    redeem = b"\x00\x14" + pubkey_hash
    payload = b"\x05" + _hash160(redeem)
    return _b58encode(payload + _checksum(payload))


def _bech32_polymod(values: List[int]) -> int:
    chk = 1
    for v in values:
        top = chk >> 25
        chk = (chk & 0x1FFFFFF) << 5 ^ v
        for i in range(5):
            if (top >> i) & 1:
                chk ^= BECH32_GEN[i]
    return chk


def _convertbits(data: bytes, frombits: int, tobits: int) -> List[int]:
    acc = bits = 0
    out: List[int] = []
    mask = (1 << tobits) - 1
    for v in data:
        acc = ((acc << frombits) | v) & 0xFFFFFFFF
        bits += frombits
        while bits >= tobits:
            bits -= tobits
            out.append((acc >> bits) & mask)
    if bits:
        out.append((acc << (tobits - bits)) & mask)
    return out


def _bech32(pubkey: bytes, hrp: str = "bc") -> str:
    data = [0] + _convertbits(_hash160(pubkey), 8, 5)
    hrp_exp = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    chk = _bech32_polymod(hrp_exp + data + [0] * 6) ^ 1
    tail = "".join(BECH32_CHARSET[(chk >> 5 * (5 - i)) & 31] for i in range(6))
    return hrp + "1" + "".join(BECH32_CHARSET[d] for d in data) + tail


def _keccak256(data: bytes) -> bytes:
    if not HAS_KECCAK:
        raise RuntimeError("Install pycryptodome for EVM address derivation")
    h = _keccak.new(digest_bits=256)
    h.update(data)
    return h.digest()


def _evm_address(privkey: bytes) -> str:
    uncompressed = _pubkey_bytes(privkey, compressed=False)[1:]
    raw_hex = _keccak256(uncompressed)[-20:].hex()
    checksum_hex = _keccak256(raw_hex.encode("ascii")).hex()
    return "0x" + "".join(
        ch.upper() if int(checksum_hex[i], 16) >= 8 else ch
        for i, ch in enumerate(raw_hex)
    )


def _sol_address(seed_key: bytes) -> str:
    if not HAS_NACL:
        raise RuntimeError("Install PyNaCl for SOL address derivation")
    return _b58encode(bytes(_SigningKey(seed_key).verify_key))


def derive_addresses(mnemo: Mnemonic, mnemonic: str, passphrase: str = "") -> List[DerivedAddress]:
    seed = mnemo.to_seed(mnemonic, passphrase=passphrase)
    out: List[DerivedAddress] = []

    if "btc" in CHAINS:
        p44, p49, p84 = "m/44'/0'/0'/0/0", "m/49'/0'/0'/0/0", "m/84'/0'/0'/0/0"
        pub44 = _pubkey_bytes(_derive_secp256k1(seed, p44), True)
        pub49 = _pubkey_bytes(_derive_secp256k1(seed, p49), True)
        pub84 = _pubkey_bytes(_derive_secp256k1(seed, p84), True)
        out.extend([
            DerivedAddress("btc", "legacy", p44, _p2pkh(pub44)),
            DerivedAddress("btc", "p2sh-segwit", p49, _p2sh(_hash160(pub49))),
            DerivedAddress("btc", "segwit", p84, _bech32(pub84)),
        ])

    if "evm" in CHAINS:
        path = "m/44'/60'/0'/0/0"
        out.append(DerivedAddress("evm", "ethereum", path, _evm_address(_derive_secp256k1(seed, path))))

    if "sol" in CHAINS:
        path = "m/44'/501'/0'/0'"
        out.append(DerivedAddress("sol", "solana", path, _sol_address(_derive_ed25519(seed, path))))

    return out


async def _request_json(
    session: aiohttp.ClientSession,
    sem: asyncio.Semaphore,
    method: str,
    url: str,
    payload: Optional[Dict[str, Any]] = None,
) -> Tuple[Optional[Any], Optional[str]]:
    async with sem:
        for attempt in range(MAX_RETRIES + 1):
            try:
                req = session.get(url) if method == "GET" else session.post(url, json=payload)
                async with req as resp:
                    if resp.status == 200:
                        return await resp.json(content_type=None), None
                    if resp.status == 429 and attempt < MAX_RETRIES:
                        retry_after = resp.headers.get("Retry-After")
                        try:
                            delay = float(retry_after) if retry_after else 1.5 * (2 ** attempt)
                        except ValueError:
                            delay = 1.5 * (2 ** attempt)
                        await asyncio.sleep(min(delay, 30.0))
                        continue
                    if 500 <= resp.status < 600 and attempt < MAX_RETRIES:
                        await asyncio.sleep(1.5 * (2 ** attempt))
                        continue
                    return None, f"HTTP {resp.status}"
            except asyncio.TimeoutError:
                if attempt < MAX_RETRIES:
                    await asyncio.sleep(1.5 * (2 ** attempt))
                    continue
                return None, "timeout"
            except aiohttp.ClientError as exc:
                if attempt < MAX_RETRIES:
                    await asyncio.sleep(1.5 * (2 ** attempt))
                    continue
                return None, type(exc).__name__
    return None, "retries exhausted"


def _parse_hex_int(value: Any) -> Optional[int]:
    if not isinstance(value, str):
        return None
    try:
        return int(value, 16)
    except ValueError:
        return None


async def _query_btc(
    session: aiohttp.ClientSession, sem: asyncio.Semaphore, ep: BtcEndpoint, address: str
) -> Tuple[Optional[int], Optional[int], Optional[str]]:
    data, err = await _request_json(session, sem, "GET", ep.url.format(address=address))
    if err or not isinstance(data, dict):
        return None, None, f"{ep.name}:{err or 'invalid'}"
    if ep.kind == "esplora":
        stats = data.get("chain_stats")
        if not isinstance(stats, dict):
            return None, None, f"{ep.name}:missing chain_stats"
        sats = int(stats.get("funded_txo_sum", 0)) - int(stats.get("spent_txo_sum", 0))
        return sats, int(stats.get("tx_count", 0)), None
    if "final_balance" not in data:
        return None, None, f"{ep.name}:missing final_balance"
    return int(data.get("final_balance", 0)), int(data.get("n_tx", 0)), None


async def _query_evm(
    session: aiohttp.ClientSession, sem: asyncio.Semaphore, url: str, address: str
) -> Tuple[Optional[int], Optional[int], Optional[str]]:
    payload = {"jsonrpc": "2.0", "id": 1, "method": "eth_getBalance", "params": [address, "latest"]}
    data, err = await _request_json(session, sem, "POST", url, payload)
    if err or not isinstance(data, dict):
        return None, None, f"{url}:{err or 'invalid'}"
    wei = _parse_hex_int(data.get("result"))
    if wei is None:
        return None, None, f"{url}:bad result"
    tx_count: Optional[int] = None
    if CHECK_TXS:
        tx_payload = {"jsonrpc": "2.0", "id": 2, "method": "eth_getTransactionCount", "params": [address, "latest"]}
        tx_data, tx_err = await _request_json(session, sem, "POST", url, payload=tx_payload)
        if not tx_err and isinstance(tx_data, dict):
            tx_count = _parse_hex_int(tx_data.get("result"))
    return wei, tx_count, None


async def _query_sol(
    session: aiohttp.ClientSession, sem: asyncio.Semaphore, url: str, address: str
) -> Tuple[Optional[int], Optional[int], Optional[str]]:
    payload = {"jsonrpc": "2.0", "id": 1, "method": "getBalance", "params": [address]}
    data, err = await _request_json(session, sem, "POST", url, payload)
    if err or not isinstance(data, dict) or not isinstance(data.get("result"), dict):
        return None, None, f"{url}:{err or 'invalid'}"
    lamports = int(data["result"].get("value") or 0)
    tx_count: Optional[int] = None
    if CHECK_TXS:
        sig_payload = {"jsonrpc": "2.0", "id": 2, "method": "getSignaturesForAddress", "params": [address, {"limit": 1}]}
        sig_data, sig_err = await _request_json(session, sem, "POST", url, payload=sig_payload)
        if not sig_err and isinstance(sig_data, dict) and isinstance(sig_data.get("result"), list):
            tx_count = len(sig_data["result"])
    return lamports, tx_count, None


async def check_address(
    session: aiohttp.ClientSession, sem: asyncio.Semaphore, derived: DerivedAddress
) -> BalanceResult:
    if derived.chain == "btc":
        raw = await asyncio.gather(*(
            _query_btc(session, sem, ep, derived.address) for ep in PUBLIC_ENDPOINTS["btc"]
        ))
        divisor, fmt = 1e8, "{:.8f} BTC"
    elif derived.chain == "evm":
        raw = await asyncio.gather(*(
            _query_evm(session, sem, url, derived.address) for url in PUBLIC_ENDPOINTS["evm"]
        ))
        divisor, fmt = 1e18, "{:.6f} ETH"
    elif derived.chain == "sol":
        raw = await asyncio.gather(*(
            _query_sol(session, sem, url, derived.address) for url in PUBLIC_ENDPOINTS["sol"]
        ))
        divisor, fmt = 1e9, "{:.6f} SOL"
    else:
        return BalanceResult(derived, None, False, None, f"unsupported chain:{derived.chain}")

    values = [v for v, _, err in raw if err is None and v is not None]
    txs = [t for _, t, err in raw if err is None and t is not None]
    errs = [err for _, _, err in raw if err is not None]

    if not values:
        return BalanceResult(derived, None, False, None, " | ".join(errs))

    amount = max(values)
    tx_count = max(txs) if txs else None
    return BalanceResult(
        derived=derived,
        balance=fmt.format(amount / divisor),
        has_balance=amount > 0,
        tx_count=tx_count,
        error=" | ".join(errs) if errs else None,
    )


def append_find(mnemonic: str, res: BalanceResult) -> None:
    entry = {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "chain": res.derived.chain,
        "label": res.derived.label,
        "path": res.derived.path,
        "address": res.derived.address,
        "balance": res.balance,
        "tx_count": res.tx_count,
        "mnemonic": mnemonic,
    }
    with FINDS_FILE.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(entry) + "\n")


async def run() -> None:
    mnemo = Mnemonic("english")
    strength = WORD_STRENGTH[WORD_COUNT]
    sem = asyncio.Semaphore(CONCURRENCY)
    timeout = aiohttp.ClientTimeout(total=REQUEST_TIMEOUT)
    stop = asyncio.Event()

    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop.set)
        except NotImplementedError:
            pass

    seeds = checks = hits = errors = 0
    connector = aiohttp.TCPConnector(limit=0)
    headers = {"User-Agent": "seedcheck/1.0"}

    print(f"seedcheck running | chains={','.join(CHAINS)} | Ctrl+C to stop")
    async with aiohttp.ClientSession(connector=connector, timeout=timeout, headers=headers) as session:
        while not stop.is_set():
            seeds += 1
            mnemonic = mnemo.generate(strength=strength)
            derived_list = derive_addresses(mnemo, mnemonic, PASSPHRASE)
            results = await asyncio.gather(*(
                check_address(session, sem, d) for d in derived_list
            ))
            for res in results:
                checks += 1
                if res.error and res.balance is None:
                    errors += 1
                    continue
                if res.has_balance or (CHECK_TXS and (res.tx_count or 0) > 0):
                    hits += 1
                    append_find(mnemonic, res)
                    print(
                        f"\nALERT HIT | chain={res.derived.chain} path={res.derived.path} "
                        f"addr={res.derived.address} bal={res.balance} txs={res.tx_count}"
                    )
            print(f"\rseeds={seeds} checks={checks} hits={hits} errors={errors}", end="", flush=True)
            if CYCLE_DELAY > 0 and not stop.is_set():
                try:
                    await asyncio.wait_for(stop.wait(), timeout=CYCLE_DELAY)
                except asyncio.TimeoutError:
                    pass
    print(f"\nstopped | seeds={seeds} checks={checks} hits={hits} errors={errors}")


def main() -> None:
    try:
        asyncio.run(run())
    except KeyboardInterrupt:
        print("\nstopped", file=sys.stderr)
        sys.exit(130)


if __name__ == "__main__":
    main()