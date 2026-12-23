#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Review pins for state proof, key encoding, host comparison and signed release.

The pins detect edits. They do not certify a running binary, authenticate a
state commitment, establish event provenance or replace kernel checking.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

from check_exact_pips import ROOT, functions, single
import state_layout

MODULES = """StateRoot StateTree StatePoint StateOpening StateJournal StateCompare
StateRecord StateCell StateReading StateHistory StateReplay StateExamples
StateIndex StateCatalog StatePrincipals StateClaim
NativeStateEvidence NativeStateExample NativeStateCatalog""".split()

REVIEWED = {
    "StateRoot": "31f4d3b56b5c41233c5784d389d1ba96c88559e6ee6272f781cbe1a0cdff10da",
    "StateTree": "ae8b2da63a1eed190cd933964cb023fb1b0514459b77deaf45c1c6f56f906d69",
    "StatePoint": "89184929185ec594e68d5b9e0e7e3dd921743542a1b9d70abb94f7f9dc523f2b",
    "StateOpening": "ce604967332a1cbb3c27667f800f5c8688549766aee4177409463a763022f7a3",
    "StateJournal": "65cd55ff94c4780a7b7a466582e3739387b1093c911493a08a27bcd976f64543",
    "StateCompare": "8ad2718b4caf467c1b4e8a327b51f73018593b92c670481a473514be84dd86d0",
    "StateRecord": "0ba759aa248e527010abe13d188f3f5ef04e04d885c8bbdda63d0129b9023fb5",
    "StateCell": "7747e201bef7849f317ec640ad1717a9721a5308deff3138918c166c0e1446eb",
    "StateReading": "38de4c867961edd6d8993782e8040256b6e61f1bbfd1c83336b80fb62f5ae817",
    "StateHistory": "0db643caec6dacb07363e73d775134b4b63f419164b62699748e8c44c60c33fa",
    "StateReplay": "e20936785b32f1f4a31ff26538153daf0d61967d61025b9094c7aa096b8df702",
    "StateExamples": "b8cf3bb59013e3f0c7278f9c7455fd3c96e584dae1844bc534466d8cb25aed01",
    "StateIndex": "c2a556df1eb434b65f79e520ccc4152f9639dcb7239b6af4ed359b59b9c23426",
    "StateCatalog": "cfee8257630cfc9174e6410315a2d28727a3a21fbc985baeee9d295b2c16f216",
    "StatePrincipals": "019fc85038ee763b159c849d9a2c098efaf82940fd42084dd90ae1c6346e6960",
    "StateClaim": "3b74301e39f56c5e691bf93163aa547f608143fd4846d79f3e0cccc153df5530",
    "NativeStateEvidence": "31dc3747275f92193cb1f48fa41f25f0645f86a05235a09fc9fe33323e3a5c98",
    "NativeStateExample": "61530984a48f8bae197402180bb1fc144a38a531094ba643e037d93191accccf",
    "NativeStateCatalog": "ac9c5622a535066d075472793078878794be10f50a9ed2e4d7909393a6c06eea",
    "hash": "ba80dd3f8957c79f8c6e6e63ac263b1bb17e762ee22092c5885a79741ca53775",
    "tree": "3dada63b13bab0f5506e6b4931a6adcdd74763c5d9ca744d7bfd5632a77c205d",
    "resident": "899b84c6b5d2dd05ff62913a74cc2a49401b7b449d965e479a4477519f6e73db",
    "point_size": "07ee96bc9628ff0eb30c7db4c9aa403e53316f4f988f7cda9ed784e250dc7f01",
    "point": "d815668f3d5e8bfde84d8d14f0ba40f210349fd9b8c8356431d18e660e5f528f",
    "record": "145f73ba288069e72af2cf21cdb29c92c3146e1c52b6e448583147c176595de4",
    "values": "d36ff77f1bb7a05f349087312da6e6e9b9614b22e26d4dafa6c83e69e1901191",
    "key": "ae38d33467ff66a32c3806d1e16f80237cf8aadc1d1d8f5474a90ae68a5f4082",
    "paths": "54dd442ad1d1428dfe67ac0009516d4e1aa42733699d4afed1476993d3642ba0",
    "lowering": "4766f880e0ac059946da9def9673ea7d56b574d121f24cd9ee6363f9725718f3",
    "comparator": "e1e9668e9add2db23c847bded8a9b28bcb9ff06a3eb3fbd4a194010874039fb4",
    "core": "71db70b428a09f369d2712321611117fe17485626068bd91dae347600c8a27fe",
}


def lean_sources(root: Path = ROOT) -> dict[str, str]:
    return {unit: (root / "formal" / ("" if unit.startswith("Native") else "SoraSwap")
                   / f"{unit}.lean").read_text() for unit in MODULES}


def iroha_sources(iroha: Path) -> dict[str, str]:
    crates = iroha / "crates"

    def load(name):
        return (crates / name).read_text()

    def before_tests(name):
        src = load(name)
        if "\n#[cfg(test)]\nmod tests" not in src:
            raise ValueError(f"missing test boundary in {name}")
        return src.split("\n#[cfg(test)]\nmod tests", 1)[0]

    hashes = load("iroha_crypto/src/hash.rs")
    host = load("iroha_core/src/smartcontracts/ivm/host.rs")
    state = load("ivm/src/state_value.rs")
    ir = load("kotodama_lang/src/ir.rs")
    return {
        "hash": "\n".join([
            single(hashes, r"^    pub fn new\(bytes: .*?^    \}$"),
            *functions(hashes, "new_from_chunks prehashed", methods=True),
            *functions(hashes, "finalize_blake2b"),
        ]),
        "tree": load("iroha_crypto/src/merkle_map.rs"),
        "resident": load("iroha_crypto/src/merkle_map/resident.rs"),
        "point_size": single(load("ivm_abi/src/syscalls.rs"), r"^pub const STATE_MAX_VALUE_BYTES: [^\n]+$"),
        "point": before_tests("iroha_data_model/src/contract_state_proof.rs"),
        "record": before_tests("ivm_abi/src/state_value.rs"),
        "values": "\n".join(functions(state, "validate_pointer_payload decode_validated_state_value_record "
                                            "validate_state_value_record validate_state_value_record_for_policy")),
        "key": load("ivm/src/host/state_map_key.rs"),
        "paths": "\n".join(functions(load("ivm/src/host.rs"), "canonical_state_map_path "
                                    "validate_declared_state_map_key canonical_typed_state_map_path")),
        "lowering": "\n".join(functions(ir, "build_state_map_path build_state_root_path "
                                          "build_state_path_literal encode_aggregate_state_value")),
        "comparator": load("iroha_core/src/smartcontracts/ivm/host/point_state.rs"),
        "core": "\n".join([
            *functions(host, "scoped_durable_state_path durable_state_scope_prefix "
                       "durable_state_key_present durable_state_value_len durable_state_value_payload_len "
                       "enqueue_priced_instruction stage_durable_state_update finish_nested_contract_call "
                       "finish_contract_result ensure_output_budget", methods=True),
            single(host, r"^                ivm::syscalls::SYSCALL_STATE_GET => \{.*?"
                         r"(?=^                ivm::syscalls::SYSCALL_STATE_COUNT => )"),
            single(host, r"^        if let Some\(check\) = &mut self.point_state\n"
                         r"            && \(result.is_err\(\).*?^        result$"),
        ]),
    }


def validate(sources: dict[str, str]) -> None:
    if sources.keys() != REVIEWED.keys():
        raise ValueError("changed state-evidence review inventory")
    for name, src in sources.items():
        if sha256(src.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review state evidence changes in {name}")


def verify_vectors(text: str, src: str) -> None:
    """Compare independent, locally generated Rust bytes to the Lean fixtures."""
    rows = text.splitlines()
    data = dict(line.split("=", 1) for line in rows)
    if len(data) != len(rows):
        raise ValueError("repeated vector name")
    for key, label in (("key", "rustKey"), ("value", "rustValue")):
        term = single(src, rf"^def {label} := [^\n]+(?:\n +[^\n]+)*")
        if "".join(re.findall(r'"([0-9a-f]+)"', term)) != data[f"cover.{key}"]:
            raise ValueError(f"changed Rust record {key}")
    path = data["cover.path"]
    if (not path.endswith(data["cover.key"]) or
            f'path = utf8 ("{path.removesuffix(data["cover.key"])}" ++ rustKey)' not in src or
            f'hex (commitment state).val = "{data["cover.root"]}"' not in src):
        raise ValueError("changed Rust scoped path or opening root")
    nums = re.sub(r"\s+", "", src)
    for name, marker in (("alpha.root", "deftop:Word:=⟨"), ("alpha.0.sibling", "defsibling:Word:=⟨"),
                         ("int.hash", "(Shape.scalar.integer).digest.val="),
                         ("pot.hash", "Shape.pot.digest.val="), ("position.hash", "Shape.position.digest.val=")):
        expected = "[" + ",".join(map(str, bytes.fromhex(data[name]))) + "]"
        if marker + expected not in nums:
            raise ValueError(f"changed Rust vector {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--vectors", type=Path, help="stdout of the local Rust fixture generator")
    args = parser.parse_args()
    sources = lean_sources()
    validate(sources | iroha_sources(args.iroha))
    if state_layout.project() != state_layout.TARGET.read_text():
        raise ValueError("stale Kotodama durable state layout")
    if args.vectors:
        verify_vectors(args.vectors.read_text(), sources["StateExamples"])
    print("Checked accumulated state proofs, typed point reads and signed approval inputs")
