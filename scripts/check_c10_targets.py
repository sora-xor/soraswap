# SPDX-License-Identifier: Apache-2.0
"""Generate C10 CALL_CONTRACT witnesses for the checked local bundle.

Python proposes source positions, registers, table indices, edges and
intermediate digest states. Lean rechecks them against the original files.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import blake2b
import struct

import c10_header
import check_asset_access as access
import code_digest
from verify_contract_proofs import DELEGATIONS, Images


def artifact_hash(raw: bytes) -> int:
    digest = bytearray(blake2b(code_digest.DOMAIN + raw, digest_size=32).digest())
    digest[-1] |= 1
    return int.from_bytes(digest, "little")


@dataclass(frozen=True)
class Call:
    index: int
    arg_reg: int
    inputs: int
    frame: int
    outputs: int
    ordinal: int


def candidate(raw: bytes, words: list[int], pc: int, expected: int) -> Call:
    if not 5 <= pc < len(words) or words[pc] != 0x600000a9:
        raise ValueError("missing C10 CALL_CONTRACT word")
    binding, args, inputs, frame, outputs = words[pc - 5:pc]
    if (binding >> 16 != 0x3458 or (args & 0xfff83fff) != 0x20600000
            or inputs >> 16 != 0x3568 or frame >> 14 != 0x2077c000 >> 14
            or frame & 0x2000 or outputs >> 16 != 0x3578):
        raise ValueError(f"unexpected C10 call setup at word {pc}")
    index = binding & 65535
    base = 56 + int.from_bytes(raw[52:56], "little")
    if index >= int.from_bytes(raw[base + 4:base + 8], "little"):
        raise ValueError("invalid binding index")
    desc = base + 16 + 8 * index
    start = base + int.from_bytes(raw[desc:desc + 8], "little")
    body = raw[start + 47:start + 85]
    if len(body) != 38 or body[0] != 32 or body[33] != 4:
        raise ValueError("invalid binding payload")
    if int.from_bytes(body[1:33], "little") != expected:
        raise ValueError("binding is for another child artifact")
    return Call(index, (args >> 14) & 31, inputs & 65535, frame & 16383,
                outputs & 65535, int.from_bytes(body[34:38], "little"))


@dataclass(frozen=True)
class Parent:
    group: str
    rows: str
    depth: int
    sites: int
    pairs: int
    methods: int
    child: int
    digest: int


def parent(images: Images, nodes: dict, owner: str) -> Parent:
    import check_c10 as flow

    public = sorted(name for name, node in nodes.items() if node.kind != "private")
    route = DELEGATIONS[owner]
    if images.dependencies[owner] != [route.callee]:
        raise ValueError(f"{owner}: unexpected compiled child")
    raw = bytes.fromhex(images.files[owner]["artifact_hex"])
    child = bytes.fromhex(images.files[route.callee]["artifact_hex"])
    digest = artifact_hash(child)
    _, offset, methods = c10_header.parse(raw)
    entries = c10_header.parse(child)[2]
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    edges = [flow.outgoing(i, word) for i, word in enumerate(words)]
    sites = [i for i, w in enumerate(words) if flow.service(w) == 0xa9]
    if not 1 <= len(sites) <= 5:
        raise ValueError(f"{owner}: need 1 to 5 nested sites for five-bit labels")
    distances = [0] * len(words)
    seeds = [0] * len(words)
    calls = []
    for j, pc in enumerate(sites):
        x = candidate(raw, words, pc, digest)
        seeds[pc] = 1 << j
        distances[pc - 5:pc + 1] = range(6)
        if x.ordinal >= len(entries):
            raise ValueError(f"{owner}: binding outside embedded child directory")
        method, address = entries[x.ordinal]
        name = f"{route.callee}.{method}"
        if name not in public:
            raise ValueError(f"{owner}: undeclared child method {name}")
        calls.append(f'⟨⟨{pc},{seeds[pc]},"{name}"⟩,{x.index},{x.arg_reg},{x.inputs},'
                     f'{x.frame},{x.outputs},{x.ordinal},"{method}",{address}⟩')
    flags = flow.propagate(edges, seeds)
    rows = []
    pairs = callers = 0
    for method, address in methods:
        paths = flow.witnesses(edges, {pc: pc for pc in sites}, address // 4)
        if sum(seeds[i] for i in paths) != flags[address // 4]:
            raise ValueError(f"{owner}.{method}: target closure disagrees with paths")
        pairs += len(paths)
        callers += bool(paths)
        proofs = ",".join(f"({pc},{path})" for pc, path in paths.items())
        rows.append(f'⟨{public.index(owner + "." + method)},[{proofs}]⟩')
    k = list(images.files).index(route.callee)
    group = f'⟨{flow.pack(distances):#x},{flow.pack(flags):#x},[{",".join(calls)}]⟩'
    return Parent(group, "[" + ",".join(rows) + "]", (len(words) - 1).bit_length(),
                  len(sites), pairs, callers, k, digest)


def evidence(images: Images, parents: dict[str, Parent]) -> tuple[str, tuple[str, ...]]:
    files = list(images.files.items())
    if set(parents) != set(DELEGATIONS) or not parents.keys() <= images.files.keys():
        raise ValueError("incomplete C10 caller inventory")
    children = sorted({p.child for p in parents.values()})
    lines = ["open SoraSwap", "set_option maxHeartbeats 60000000", "set_option maxRecDepth 65536"]
    names, calls, results = [], [], []
    lines.append("def targetFiles : List CodeImage.File := [" +
                 ",".join(f"raw{i}" for i in range(len(files))) + "]")
    for k in children:
        raw = bytes.fromhex(files[k][1]["artifact_hex"])
        lines += [
            code_digest.declarations(k, raw),
            f"theorem childLayout{k} : CodeC10Image.layout raw{k} := by decide +kernel",
        ]
        names.extend((f"digest{k}", f"childLayout{k}"))
    for i, (owner, file) in enumerate(files):
        claim = f"theorem targetFile{i} : CodeC10Targets.Result targetFiles bundle raw{i} roots{i}"
        names.append(f"targetFile{i}")
        results.append(f"targetFile{i}")
        if owner not in parents:
            raw = bytes.fromhex(file["artifact_hex"])
            size = (len(raw) - c10_header.parse(raw)[1]) // 4
            lines += [claim + " [] :=",
                      f"  CodeC10Targets.leaf (depth := {(size - 1).bit_length()}) (by decide +kernel)"]
            calls.append("[]")
            continue
        p = parents[owner]
        k = p.child
        calls.append(f"targetGroup{i}.calls")
        lines += [
            f"def targetGroup{i} : CodeC10TargetRows.Group := {p.group}",
            f"def targetRows{i} : List CodeC10TargetRows.Row := {p.rows}",
            f"theorem targetEdges{i} : CodeC10TargetFlow.check (CodeImage.text raw{i}) "
            f"targetGroup{i}.marks {p.depth} := by decide +kernel",
            f"theorem targetLinks{i} : CodeC10TargetRows.accepted raw{i} raw{k} {p.digest:#x} "
            f"targetGroup{i} := by decide +kernel",
            f"theorem targetPaths{i} : CodeC10TargetRows.check raw{i} targetGroup{i} bundle "
            f"roots{i} targetRows{i} := by decide +kernel",
            claim + f" targetGroup{i}.calls :=",
            f"  CodeC10Targets.parent (List.mem_of_getElem? (i := {k}) rfl) childLayout{k} digest{k}",
            f"    (by decide +kernel) targetEdges{i} targetLinks{i} targetPaths{i}",
        ]
        names.extend((f"targetEdges{i}", f"targetLinks{i}", f"targetPaths{i}"))
    count = sum(p.sites for p in parents.values())
    lines += [
        "def targetCalls : List (List CodeC10TargetRows.Call) := [" + ",".join(calls) + "]",
        f"theorem targetCount : targetCalls.flatten.length = {count} := by decide +kernel",
        "theorem checkedTargets : CodeC10Targets.All targetFiles bundle [" +
        ",".join(f"(raw{i},roots{i})" for i in range(len(files))) + "] targetCalls :=",
        "  ⟨" + ",".join(results) + ",trivial⟩",
    ]
    return "\n".join(lines), (*names, "targetCount", "checkedTargets")


def registry(images: Images, children: set[int]) -> str:
    """Reuse the nested proofs and prove the remaining full artifact identities."""
    files = list(images.files.values())
    if not files or not children <= set(range(len(files))):
        raise ValueError("invalid C10 registry inventory")
    digests, lines = [], []
    for i, file in enumerate(files):
        raw = bytes.fromhex(file["artifact_hex"])
        digests.append(f"{artifact_hash(raw):#x}")
        if i not in children:
            lines.append(code_digest.declarations(i, raw))
    if len(set(digests)) != len(files):
        raise ValueError("ambiguous C10 artifact identity")
    witnesses = [f"digest{i}" for i in range(len(files))]
    lines += [
        "def registryCodes : List Nat := [" + ",".join(digests) + "]",
        "theorem registryCheck : CodeC10Registry.Verified compiled registryCodes := by",
        "  constructor",
        "  · simp only [compiled, registryCodes, List.map_cons, List.map_nil,",
        "      CodeC10Registry.digest, " + ", ".join(witnesses) + "]",
        "  · decide +kernel",
        access.theorem_audit((*witnesses, "registryCheck")),
    ]
    return "\n".join(lines)


def extend(source: str, images: Images, nodes: dict) -> tuple[str, str]:
    """Extend the same C10 projection that defines compiled and bundle."""
    parents = {owner: parent(images, nodes, owner) for owner in DELEGATIONS}
    checks, names = evidence(images, parents)
    proof = "\n".join([
        "import SoraSwap.CodeC10Chain", "import SoraSwap.CodeC10Registry", source, checks,
        "theorem nestedTargets : CodeC10Targets.All (compiled.map (·.file)) bundle",
        "    (compiled.map (fun x => (x.file,x.directory))) targetCalls := checkedTargets",
        "theorem linkedDispatch : CodeC10Dispatch.Verified compiled bundle targetCalls :=",
        "  CodeC10Dispatch.checked instructionTrace nestedTargets",
        "theorem linkedChain : CodeC10Chain.Verified compiled bundle targetCalls :=",
        "  ⟨linkedDispatch, by decide +kernel⟩",
        access.theorem_audit((*names, "nestedTargets", "linkedDispatch", "linkedChain")),
        registry(images, {p.child for p in parents.values()}),
    ])
    count = sum(p.sites for p in parents.values())
    pairs = sum(p.pairs for p in parents.values())
    methods = sum(p.methods for p in parents.values())
    children = len({p.child for p in parents.values()})
    return proof, (f"Lean checked {count} C10 nested sites, {pairs} static paths from "
                   f"{methods} public methods and {children} complete child artifact hashes. "
                   f"Lean verified {len(images.files)} distinct full-image hashes for registry lookup.")
