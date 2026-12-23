#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the public source path from verify-call arguments to a BLAKE3 digest.

The Lean fragment models distinct object keys with string values and an
absent zero-argument payload. Artifact and schema admission, parsing, Rust
execution and correspondence to a running binary remain external.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]

# Hash only the reviewed source regions, retaining literal whitespace.
REVIEWED = {
    "build": "61ca785eaad2ba05b08b773fef9224c0c9c294854ec91a3745acd492dbf2a420",
    "dispatch": "02a57858210b777696219b889515ce531c5afd9b4ba3095be0445e3140193489",
    "verifier": "16f9117c2c39f2f4edf9e5e657c0a1ab60095a1a0339bf69d655f662a407e0cf",
    "string_leaves": "1613647f033bfb63be9038724a0abcbd2ae4e4672541f356cf9b081214d245f5",
    "arguments": "e19ce1b1bbca394de25185a7fde2cf6baa73ffd70bcd5ca09aed18ec3cfa1677",
    "ordered_map": "b700c6ad3d386a34dc4b7a369b0874398a50ee4d71eee2278e8055908d041da8",
    "compact": "388ac8f13b58083d6485276883a876379d82280edbccb906eaee8d09a5e120f8",
    "escaping": "ef3909354c0fce0bce6e1b382e8c8c467132fc884df3e541a6548f8fef80738f",
    "utf8_runs": "6080734868c81ce03ded25be7592d6c14343ca64fc62c849ab9b44576ce2ef90",
}


def project_sources(project: Path = ROOT) -> dict[str, str]:
    tool = project / "tools/contract_deploy"
    lean = project / "formal/SoraSwap"
    return {
        "build": (tool / "build.sh").read_text(encoding="utf-8"),
        "main": (tool / "src/main.rs").read_text(encoding="utf-8"),
        "verify": (tool / "src/call_intent.rs").read_text(encoding="utf-8"),
        **{m: (lean / f"{m}.lean").read_text(encoding="utf-8")
           for m in ("BodyCodec", "AssetPayload", "ClientEcho")},
    }


def sources(iroha: Path, project: Path = ROOT) -> dict[str, str]:
    deploy = iroha / "crates/iroha_contract_deploy"
    norito = iroha / "crates/norito/src"
    return {
        **project_sources(project),
        "workspace": (iroha / "Cargo.toml").read_text(encoding="utf-8"),
        "lock": (iroha / "Cargo.lock").read_text(encoding="utf-8"),
        "manifest": (deploy / "Cargo.toml").read_text(encoding="utf-8"),
        "deploy": (deploy / "src/lib.rs").read_text(encoding="utf-8"),
        "call": (deploy / "src/call.rs").read_text(encoding="utf-8"),
        "json": (norito / "lib.rs").read_text(encoding="utf-8"),
        **{m: (norito / "json" / f"{m}.rs").read_text(encoding="utf-8")
           for m in ("bounded", "escape", "preflight")},
    }


def dependencies(s: dict[str, str]) -> None:
    workspace = tomllib.loads(s["workspace"])
    deps = workspace["workspace"]["dependencies"]
    manifest = tomllib.loads(s["manifest"])
    # The generated manifest carries the workspace requirement. Its initial
    # lock file has one reviewed, newer compatible resolution.
    if (deps.get("blake3") != "1.8.2"
            or deps.get("norito") != {"path": "crates/norito", "default-features": False}
            or manifest["package"]["name"] != "iroha_contract_deploy"
            or manifest["dependencies"].get("norito") !=
            {"workspace": True, "default-features": False, "features": ["json"]}):
        raise ValueError("review native JSON and BLAKE3 dependencies")
    for name, spec in workspace.get("patch", {}).get("crates-io", {}).items():
        if name in {"blake3", "norito", "iroha_contract_deploy"} or set(spec) != {"path"}:
            raise ValueError("review native dependency patch")
    packages = tomllib.loads(s["lock"])["package"]
    for name in ("iroha_contract_deploy", "norito", "blake3"):
        rows = [p for p in packages if p["name"] == name]
        if len(rows) != 1:
            raise ValueError(f"expected one locked {name}")
        row = rows[0]
        if name == "blake3":
            if (row["version"] != "1.8.7"
                    or row.get("source") != "registry+https://github.com/rust-lang/crates.io-index"
                    or row.get("checksum") != "6d9e454fc11f76977dc803893aff6304ed33d6a26efae8696573bea74baa27ae"):
                raise ValueError("review BLAKE3 lock")
        elif "source" in row or (name == "iroha_contract_deploy" and "norito" not in row["dependencies"]):
            raise ValueError(f"review local {name} lock")


def one(source: str, pattern: str) -> str:
    found = list(re.finditer(pattern, source, re.MULTILINE | re.DOTALL))
    if len(found) != 1:
        raise ValueError(f"expected one argument-source match for {pattern}")
    return found[0].group()


def function(source: str, name: str, indent: int = 0) -> str:
    pad = " " * indent
    return one(source, rf"^{pad}(?:pub(?:\(super\))? )?(?:unsafe )?fn {name}[<(].*?^{pad}\}}$")


def local(s: dict[str, str]) -> dict[str, str]:
    def definitions(module: str, names: str) -> str:
        return "\n".join(one(s[module], rf"^def {name} [^\n]*(?:\n  [^\n]*)*") for name in names.split())

    rust = s["verify"]
    # check_privacy.py covers the rest of this verifier and the console handoff.
    return {
        # The stand-alone tool generates its manifest and starts with Iroha's lock.
        "build": s["build"],
        "dispatch": one(s["main"], r"^mod call_intent;$") +
                    one(s["main"], r"^    if args\.command == Command::VerifyCall \{.*?^    \}$"),
        "verifier": "\n".join((
            one(rust, r"^use iroha_contract_deploy::[^\n]+;$"),
            one(rust, r"^use norito::json::[^\n]+;$"),
            one(rust, r"^#\[derive\(norito::derive::JsonDeserialize\)\]\nstruct Call \{.*?^\}$"),
            one(function(rust, "verify"),
                r"^    let call: Call = .*?call\.payload_digest_hex,\n.*?^    \);$"),
        )),
        # The object order and digest model are checked by check_asset_continuity.py.
        "string_leaves": "\n".join((
            definitions("AssetPayload", "item object encode"),
            definitions("BodyCodec", "control escape quote"),
            definitions("ClientEcho", "utf8"),
        )),
    }


def native(s: dict[str, str]) -> dict[str, str]:
    call, json, bridge, escape = (s[k] for k in ("call", "json", "bounded", "escape"))
    return {
        # Some(schema) returns the original payload after argument admission.
        # Only the schema-less, zero-parameter empty object returns None.
        "arguments": "\n".join((
            one(s["deploy"], r"^pub mod call;$"),
            one(call, r"^use norito::json::Value;$"),
            one(call, r"^const ARGUMENT_BYTES: [^\n]+;$"),
            one(call, r"^const ARGUMENT_LIMITS: [^\n]+\n    [^\n]+;$"),
            one(call, r"^type CheckedArguments = \(.*?^\);$"),
            *(function(call, name) for name in ("admit_arguments", "verified_call_artifact",
                                               "entrypoint_arguments", "trusted_contract_intent")),
        )),
        # Native Value::Object is BTreeMap<String, Value>.
        "ordered_map": "\n".join((
            one(json, r"^    pub mod native \{.*?^        use std::[^\n]+;$"),
            one(json, r"^        pub type Map = [^\n]+;$"),
            one(json, r"^        pub enum Value \{.*?^        \}$"),
            function(json, "as_object", 12),
            one(json, r"^    pub type Map = native::Map;.*?^    pub type Value = native::Value;$"),
        )),
        # to_json writes Value through the unbounded sink, with compact separators.
        "compact": "\n".join((
            *(one(json, rf"^    mod {name};$") for name in ("bounded", "escape", "preflight")),
            function(json, "to_json", 4),
            one(bridge, r"^impl<T: FastJsonWrite> JsonSerialize for T \{.*?^\}$"),
            one(bridge, r"^impl FastJsonWrite for Value \{.*?^\}$"),
            one(bridge, r"^impl<'a> UnboundedJsonSink<'a> \{.*?^\}$"),
            one(bridge, r"^impl JsonWriteSink for UnboundedJsonSink<'_> \{.*?^\}$"),
            one(bridge, r"^pub trait JsonWriteSink \{.*?^\}$"),
            function(bridge, "begin_value_container"),
            function(bridge, "write_value_to"),
            function(bridge, "write_number_to"),
        )),
        # Both object names and string leaves use this escaping path. Include
        # the fast prefix scans that pass ordinary UTF-8 runs through unchanged.
        "escaping": "\n".join((
            function(bridge, "write_json_string_to"),
            function(bridge, "write_json_string_content_to"),
            function(escape, "write_content"), function(escape, "try_write_content"),
            function(escape, "escaped"),
        )),
        "utf8_runs": "\n".join((
            function(escape, "plain_prefix"), function(escape, "skip_plain_avx2"),
            function(s["preflight"], "plain_string_prefix"),
        )),
    }


def compare(parts: dict[str, str]) -> None:
    for name, body in parts.items():
        if sha256(body.encode("utf-8")).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review canonical argument source for {name}")


def check(s: dict[str, str]) -> None:
    dependencies(s)
    compare({**local(s), **native(s)})


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--project", type=Path, default=ROOT)
    args = parser.parse_args()
    check(sources(args.iroha, args.project))
    print("Checked native argument selection, compact Norito UTF-8 encoding and BLAKE3 digest binding.")


if __name__ == "__main__":
    main()
