#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare browser frames with the native verifier and Iroha builder offline.

Read AssetSignatures.lean and CallPayloadVectors.lean. Use the three kernel
examples and check_call_payload.py's 87 synthetic writer cases. The probe
checks public synthetic vectors and independently admitted local artifacts.
Its only client is a temporary RFC 8032 test fixture. No signing or RPC.
"""
import argparse
import base64
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest.mock import patch

import asset_abi
import check_call_payload as payload
from check_asset_access import graph
from check_argument_digest import digest
from check_ed25519_derivation import VECTORS as RFC8032
from check_fill_posting import sidecars
from contract_toolchain import load_project
from iroha_canonical_request_auth import _iroha_literal_crc16
import serve_contract_console as browser
from verify_contract_proofs import Snapshot, permission_tokens

ROOT = payload.ROOT
TOOL = ROOT / "tools/contract_deploy"
CACHE = ROOT / "tmp/native-intent-frames/target"


def amount(mantissa: int, scale: int) -> str:
    digits = str(mantissa).rjust(scale + 1, "0")
    return digits[:-scale] + "." + digits[-scale:] if scale else digits


def network_id() -> str:
    body = payload.NETWORK.hex().upper()
    return f"hash:{body}#{_iroha_literal_crc16('hash', body):04X}"


def capture(root: str, fields: list, charges: tuple, code: bytes,
            raw: bytes, signing: bytes, txid: bytes) -> bytes:
    address, _, method = payload.calls.target(root)
    request = {
        "authority": payload.ids.account(369)[0], "contract_address": address, "entrypoint": method,
    }
    canonical = b""
    if fields:
        request["payload"] = dict(fields)
        canonical = json.dumps(request["payload"], ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    # Estimated browser branch. Replacing the fee and creation time keeps
    # their original positions in the Python dictionary.
    request["fee_payment"] = browser.authority_fee_payment_intent(payload.GAS)
    request["creation_time_ms"] = payload.CREATED
    request["transaction_ttl_ms"] = payload.TTL
    limits = [
        {"kind": {"kind": ("nexus", "pipeline_gas")[kind], "value": None},
         "asset_definition_id": payload.ids.asset(asset)[0], "max_amount": amount(m, scale)}
        for kind, asset, m, scale in charges
    ]
    fee = {"payer": "authority", "value": {"gas_limit": payload.GAS, "charge_limits": limits}}
    browser.validate_authority_fee_payment_intent(
        fee, expected_gas_limit=payload.GAS, context=root, allow_quoted_charge_limits=True)
    prepared = browser.validate_prepared_transaction({
        "transaction_payload_b64": base64.b64encode(raw).decode("ascii"),
        "signing_message_b64": base64.b64encode(signing).decode("ascii"),
    }, context=root)
    stable = {"fee_payment": fee, "code_hash_hex": code.hex(), "payload_digest_hex": digest(canonical)}
    prepared.update(creation_time_ms=payload.CREATED, stable=stable)

    # Intercept the real helper call at the process boundary. No config,
    # deployment, environment override or native executable is consulted.
    network = network_id()
    signer = SimpleNamespace(config_path="unused", network_id=network)
    reply = json.dumps({"network_id": network, "tx_hash_hex": txid.hex()}).encode()
    with (patch.object(browser, "os", SimpleNamespace(environ={"SORASWAP_CONTRACT_DEPLOY_BIN": "probe"})),
          patch.object(browser.shutil, "which", return_value="probe"),
          patch.object(browser, "subprocess") as process):
        process.run.return_value = subprocess.CompletedProcess([], 0, stdout=reply)
        result = browser.verify_local_call_intent(ROOT, "synthetic", signer, request, prepared, Path("synthetic.img"))
        if process.run.call_count != 1 or result != txid.hex():
            raise ValueError(f"{root}: verifier must run once and return the expected transaction ID")
        frame = process.run.call_args.kwargs["input"]
    # Independent ordered rows as in SoraSwap.IntentFields. In particular
    # do not derive the expected order from the request dictionary.
    expected = {
        "authority": payload.ids.account(369)[0], "contract_address": address, "entrypoint": method,
        **({"payload": dict(fields)} if fields else {}),
        "fee_payment": fee, "creation_time_ms": payload.CREATED, "transaction_ttl_ms": payload.TTL,
        "code_hash_hex": code.hex(), "payload_digest_hex": digest(canonical),
        "signing_message_hex": signing.hex(),
    }
    header = json.dumps(expected).encode("utf-8")
    if frame != len(header).to_bytes(4, "little") + header + raw:
        raise ValueError(f"{root}: browser intent framing mismatch")
    return frame


def writer_images(roots: dict) -> dict[str, bytes]:
    """Check source signatures, compiled schemas, code hashes and compiler sidecars."""
    snapshot = Snapshot.read(ROOT)
    directory = ROOT / "artifacts/compiled"
    if (asset_abi.check(snapshot, graph(snapshot), directory) != len(roots) or
            payload.signatures(asset_abi.OUTPUT.read_text(encoding="utf-8")) != roots):
        raise ValueError("compiled project and selected writer inventory differ")
    _, contracts = load_project(ROOT / "iroha.contracts.toml")
    project = {item["name"]: item for item in contracts}
    images = {}
    for contract in sorted({root.rsplit(".", 1)[0] for root in roots}):
        item = project[contract]
        source, path = item["source"], item["artifact"]
        stem = Path(*contract.split("."))
        if (source != ROOT / "contracts" / stem.with_suffix(".ko") or
                path != directory / stem.with_suffix(".to")):
            raise ValueError(f"{contract}: reviewed artifact and source paths differ")
        with path.open("rb") as stream:
            image = stream.read(16 * 1024 * 1024 + 1)
        if not 0 < len(image) <= 16 * 1024 * 1024:
            raise ValueError(f"{contract}: invalid compiled artifact size")
        manifest = path.with_suffix(".manifest.json").read_bytes()
        code = payload.marked(payload.calls.CODE_DOMAIN + image).hex().upper()
        interface = json.loads(manifest)
        tokens = permission_tokens(snapshot.sources[source].decode("utf-8"))
        if tokens[:3] != ["seiyaku", interface["seiyaku_name"], "{"]:
            raise ValueError(f"{contract}: source seiyaku name differs from the compiler manifest")
        if interface["code_hash"] != f"hash:{code}#{_iroha_literal_crc16('hash', code):04X}":
            raise ValueError(f"{contract}: compiled manifest code hash mismatch")
        for table in sidecars(path, image):
            if {row["source_path"] for row in table} != {source.relative_to(ROOT).as_posix()}:
                raise ValueError(f"{contract}: unexpected compiler source path")
        record = path.parent / ".fingerprints" / f"{path.name}.record"
        fields = dict(line.split("=", 1) for line in record.read_text(encoding="ascii").splitlines())
        for name, data in (("artifact", image), ("manifest", manifest)):
            prefix = b"kotodama-build-output-v1\0" + name.encode() + b"\0" + len(data).to_bytes(8, "little")
            if payload.marked(prefix + data).hex() != fields[name]:
                raise ValueError(f"{contract}: {name} differs from the compiler record")
        images[contract] = image
    snapshot.verify_current(ROOT)
    return images


def fixtures(vectors: Path) -> tuple[str, int, dict[str, bytes]]:
    roots = payload.signatures((vectors / "AssetSignatures.lean").read_text(encoding="utf-8"))
    payload.inventory(roots)
    payload.compare(roots, (vectors / "CallPayloadVectors.lean").read_text(encoding="utf-8"))
    maximum = ((0, payload.ids.BASE, 2**511 - 1, 0), (1, payload.ids.SECOND, 1, 28))
    cases = [(root, charges, False) for _, root, charges in payload.CASES]
    cases.extend((root, maximum, True) for root in roots)
    images = writer_images(roots)
    rows = []
    count = 0
    for root, charges, wide in cases:
        fields, data = payload.example(root, roots[root], charges, wide)
        _, record = payload.calls.arguments(roots[root], wide)
        address, code, method = payload.calls.target(root)
        image = images[root.rsplit(".", 1)[0]]
        real = payload.marked(payload.calls.CODE_DOMAIN + image)
        for mode, code_hash in (("fixture", code), ("compiled", real)):
            if mode == "compiled":
                executable = payload.calls.encode(address, code_hash, method, record)[1]
                metadata = payload.metadata(address, code_hash, method, fields)
                raw = payload.payload(payload.NETWORK, payload.AUTHORITY, payload.CREATED, executable,
                                      payload.TTL, data[0], metadata)
                data = (data[0], metadata, raw, *payload.hashes(raw))
            frame = capture(root, fields, charges, code_hash, *data[2:])
            rows.append(" ".join([mode, root, "-" if record is None else record.hex(),
                                  *(x.hex() for x in data), frame.hex()]))
            count += len(data[2])
    if len(rows) != 180:
        raise ValueError("review native intent coverage")
    return "\n".join(rows) + "\n", count, images


def check_binary(program: Path, work: Path, cases: str) -> None:
    """Run the shipped command with no operator environment or configuration."""
    seed, public = RFC8032[0]
    if bytes.fromhex(public) != payload.ids.PUBLIC:
        raise ValueError("native intent fixture and declared authority differ")
    # The native reader requires canonical multihashes. Only a published
    # test pair is used. Never forward subprocess diagnostics from this lane.
    cfg = work / "fixture.toml"
    network = network_id()
    with os.fdopen(os.open(cfg, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600), "w") as output:
        output.write(
            'chain = "00000000-0000-0000-0000-000000000000"\n'
            f'network_id = "{network}"\n'
            'torii_url = "http://127.0.0.1:1/"\n'
            '[account]\nchain_discriminant = 369\n'
            f'public_key = "ed0120{public.upper()}"\n'
            f'private_key = "802620{seed.upper()}"\n'
        )

    def verify(image: Path, data: bytes) -> subprocess.CompletedProcess:
        return subprocess.run(
            [program, "verify-call", "--config", cfg, "--artifact", image],
            input=data, cwd=work, env={}, close_fds=True,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30,
        )

    accepted = rejected = 0
    for line in cases.splitlines():
        mode, root, _, _, _, raw, _, txid, encoded = line.split()
        if mode != "compiled":
            continue
        image = work / (root.rsplit(".", 1)[0] + ".image")
        frame = bytes.fromhex(encoded)
        start = 4 + int.from_bytes(frame[:4], "little")
        if start >= len(frame) or frame[start:].hex() != raw:
            raise ValueError(f"{root}: invalid native fixture payload")
        result = verify(image, frame)
        if result.returncode:
            raise ValueError(f"{root}: valid verify-call input failed")
        try:
            reply = json.loads(result.stdout.decode("utf-8"), object_pairs_hook=browser._unique_request_fields)
        except (ValueError, RecursionError):
            raise ValueError(f"{root}: invalid verify-call JSON") from None
        if reply != {"network_id": network, "tx_hash_hex": txid}:
            raise ValueError(f"{root}: unexpected verify-call reply")
        accepted += 1
        middle = (start + len(frame)) // 2
        altered = frame[:middle] + bytes([frame[middle] ^ 1]) + frame[middle + 1:]
        for data in (altered, frame[:-1], frame + b"\x00", frame[4:start]):
            result = verify(image, data)
            if result.returncode != 1 or result.stdout:
                raise ValueError(f"{root}: invalid frame must fail with empty stdout")
            rejected += 1
    if (accepted, rejected) != (90, 360):
        raise ValueError("incomplete verify-call binary coverage")


def probe(iroha: Path, target: Path, client: str, cases: str, count: int, images: dict[str, bytes]) -> None:
    # Reuse the deployment tool's standalone manifest generator and its
    # copied Iroha lock. Do not invoke the script's sibling-target build.
    script = (TOOL / "build.sh").read_text(encoding="utf-8")
    _, start, rest = script.partition("<<'PY'\n")
    generator, end, _ = rest.partition("\nPY\n")
    if not start or not end or script.count("<<'PY'") != 1:
        raise ValueError("review contract deployment manifest generator")
    tmp = ROOT / "tmp"
    tmp.mkdir(exist_ok=True)
    if not target.is_relative_to(tmp.resolve()) or target == tmp.resolve():
        raise ValueError("select a Cargo target directory under repository tmp/")
    with TemporaryDirectory(prefix="native-intent-", dir=tmp) as directory:
        work = Path(directory)
        src = work / "src"
        src.mkdir()
        for contract, image in images.items():
            (work / f"{contract}.image").write_bytes(image)
        (src / "main.rs").write_bytes(Path(__file__).with_name("native_intent_frames.rs").read_bytes())
        (src / "call_intent.rs").write_text(client, encoding="utf-8")
        (src / "cases.txt").write_text(cases, encoding="ascii")
        subprocess.run([sys.executable, "-", work, iroha, work], input=generator.encode(), check=True, timeout=30)
        env = dict(os.environ, CARGO_NET_OFFLINE="true", NORITO_SKIP_BINDINGS_SYNC="1",
                   CARGO_INCREMENTAL="0", CARGO_PROFILE_TEST_DEBUG="0", RUSTUP_AUTO_INSTALL="0")
        cmd = ["cargo", "test", "--quiet", "--offline", "--jobs", "3", "--manifest-path", work / "Cargo.toml",
               "--target-dir", target, "--", "--exact", "compare_native_frames", "--nocapture"]
        result = subprocess.run(cmd, cwd=iroha, env=env, stdout=subprocess.PIPE, timeout=1800)
        if result.returncode:
            sys.stderr.buffer.write(result.stdout)
            raise ValueError("native frame comparison failed")
        marker = f"checked 90 synthetic and 90 compiled frames and rejected {count} mutations".encode()
        if result.stdout.splitlines().count(marker) != 1:
            raise ValueError("missing or incomplete native frame results")

        # Generate a second manifest pointing at the unmodified production
        # entrypoint. Both builds use the same isolated dependency cache.
        cli = work / "cli"
        cli.mkdir()
        subprocess.run([sys.executable, "-", TOOL, iroha, cli], input=generator.encode(), check=True, timeout=30)
        subprocess.run(
            ["cargo", "build", "--quiet", "--offline", "--jobs", "3", "--manifest-path", cli / "Cargo.toml",
             "--target-dir", target], cwd=iroha, env=dict(env, CARGO_PROFILE_DEV_DEBUG="0"),
            check=True, timeout=1800,
        )
        check_binary(target / "debug/soraswap-contract-deploy", work, cases)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path, help="trusted Iroha workspace with offline Cargo dependencies")
    parser.add_argument("--vectors", type=Path, default=payload.DEFAULT, help="formal/SoraSwap directory")
    parser.add_argument("--target-dir", type=Path, default=CACHE, help="Cargo cache under repository tmp/")
    args = parser.parse_args()
    try:
        iroha = args.iroha.resolve(strict=True)
        sources = payload.sources(iroha)
        payload.check(sources)
        cases, count, images = fixtures(args.vectors)
        probe(iroha, args.target_dir.resolve(), sources["client"], cases, count, images)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Checked 90 synthetic and 90 compiled browser frames using {len(images)} writer artifacts.")
    print(f"Compared native payloads and both hashes. Rejected {count:,} byte mutations.")
    print("Checked 90 verify-call CLI replies and 360 rejections with empty stdout.")


if __name__ == "__main__":
    main()
