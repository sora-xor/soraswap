# SPDX-License-Identifier: Apache-2.0
"""Propose literal and reachability witnesses for CALL_CONTRACT.

Only witness generation depends on the compiler's choice of registers
for temporary values. The kernel checks the resulting operands.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import blake2b
import struct

import check_code_flow as flow
import code_header
from verify_contract_proofs import DELEGATIONS, Images


def artifact_hash(raw: bytes) -> int:
    digest = bytearray(blake2b(b"iroha:ivm:contract-artifact:v1\0" + raw, digest_size=32).digest())
    digest[-1] |= 1
    return int.from_bytes(digest, "little")


def literal(raw: bytes, i: int) -> int:
    base = 57 + int.from_bytes(raw[53:57], "little")
    if i >= int.from_bytes(raw[base+4:base+8], "little"):
        raise ValueError("invalid call literal index")
    d = base + 16 + 8*i
    return base + int.from_bytes(raw[d:d+7], "little")


@dataclass(frozen=True)
class Candidate:
    start: int
    key: int
    schema: int
    binding: int
    inputs: int
    offset: int
    outputs: int
    ordinal: int


def candidate(raw: bytes, words: list[int], pc: int, expected: int) -> Candidate:
    def scalar(i):
        return struct.unpack_from("<Q", raw, literal(raw, words[i] & 65535))[0]

    try:
        start = next(i-1 for i in range(pc-1, max(0, pc-31), -1) if flow.service(words[i]) == 0x50)
        b = next(i for i in range(start, pc) if words[i] >> 16 == 0x340b)
        if pc - b not in (5, 6):
            raise ValueError("unsupported call frame")
        index = words[b] & 65535
        pos = literal(raw, index) + 7 + 40
        if int.from_bytes(raw[pos+1:pos+33], "little") != expected:
            raise ValueError("binding is for another child artifact")
        ordinal = struct.unpack_from("<I", raw, pos + 34)[0]
        offset = words[pc-2] & 255 if pc-b == 5 else scalar(pc-3)
        return Candidate(start, words[start] & 65535, words[start+3] & 65535, index,
                         scalar(b+2), offset, scalar(pc-1), ordinal)
    except (StopIteration, struct.error) as error:
        raise ValueError(f"cannot reconstruct call at byte PC {4 * pc}") from error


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
    public = sorted(name for name, node in nodes.items() if node.kind != "private")
    route = DELEGATIONS[owner]
    raw = bytes.fromhex(images.files[owner]["artifact_hex"])
    child = bytes.fromhex(images.files[route.callee]["artifact_hex"])
    digest = artifact_hash(child)
    _, offset, methods = code_header.parse(raw)
    entries = code_header.parse(child)[2]
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    edges = [flow.outgoing(i, word) for i, word in enumerate(words)]
    sites = [i for i, w in enumerate(words) if flow.service(w) == 0xa9]
    if not 1 <= len(sites) <= 5:
        raise ValueError(f"{owner}: need 1 to 5 distinct nested call PCs for five-bit labels")
    distances = [0] * len(words)
    seeds = [0] * len(words)
    calls = []
    for j, pc in enumerate(sites):
        x = candidate(raw, words, pc, digest)
        seeds[pc] = 1 << j
        distances[x.start:pc+1] = range(pc-x.start+1)
        if x.ordinal >= len(entries):
            raise ValueError(f"{owner}: binding outside embedded child directory")
        method, address = entries[x.ordinal]
        name = f"{route.callee}.{method}"
        view = str(nodes[name].kind == "view").lower()
        calls.append(f'⟨⟨{pc},{seeds[pc]},"{name}"⟩,'
                     f'⟨{x.key},{x.schema},{x.binding},{x.inputs},{x.offset},{x.outputs}⟩,'
                     f'{x.ordinal},⟨"{method}",{address},{x.inputs},{x.outputs},{view}⟩,{public.index(name)}⟩')
    flags = flow.propagate(edges, seeds)
    target = {pc: pc for pc in sites}
    rows = []
    pairs = callers = 0
    for method, address in methods:
        paths = flow.witnesses(edges, target, address // 4)
        if sum(seeds[i] for i in paths) != flags[address // 4]:
            raise ValueError(f"{owner}.{method}: target closure disagrees with paths")
        pairs += len(paths)
        callers += bool(paths)
        proofs = ",".join(f"({pc},{path})" for pc, path in paths.items())
        rows.append(f'⟨{public.index(owner + "." + method)},[{proofs}]⟩')
    k = list(images.files).index(route.callee)
    group = f'⟨"{route.target}",{k},{flow.pack(distances):#x},{flow.pack(flags):#x},[{",".join(calls)}]⟩'
    return Parent(group, "[" + ",".join(rows) + "]", (len(words)-1).bit_length(),
                  len(sites), pairs, callers, k, digest)


def evidence(images: Images, parents: dict[str, Parent]) -> tuple[str, tuple[str, ...]]:
    names = []
    definitions = []
    branches = []
    proofs = []
    for i, owner in enumerate(images.files):
        if owner not in parents:
            proofs.append(".leaf (by decide +kernel)")
            continue
        p = parents[owner]
        k = p.child
        branches.append(f'  if f.owner = "{owner}" then some receiver{i} else')
        definitions.extend([
            f"def group{i} : CodeLink.Group := {p.group}",
            f"def rows{i} : List CodeRows.Row := {p.rows}",
            f"def receiver{i} : Receiver := ⟨group{i},⟨raw{k},roots{k},certified{k}⟩⟩",
            f"theorem sites{i} : CodePassage.check (CodeImage.text raw{i}) group{i}.marks {p.depth} = true :=",
            "  by decide +kernel",
            f"theorem accepted{i} : (group{i}.calls.all (CodeLink.accept raw{i} raw{k} bundle {p.digest:#x}"
            f" group{i})) = true := by decide +kernel",
            f"theorem pairs{i} : CodeRows.check raw{i} group{i} bundle roots{i} rows{i} = true :=",
            "  by decide +kernel",
        ])
        names.extend((f"sites{i}", f"accepted{i}", f"pairs{i}"))
        proofs.append(f"parent receiver{i} {p.digest:#x} {p.depth} rows{i} rfl rfl digest{k}"
                      f" sites{i} accepted{i} pairs{i}")
    lines = [
        "open SoraSwap SoraSwap.CodeTargets", *definitions,
        "def receivers : Directory := fun f =>", *branches, "  none",
        "theorem callTargets : All compiled bundle CodeDigest.hash receivers compiled :=",
        "  ⟨" + ",\n   ".join(proofs) + ",trivial⟩",
        "theorem callsVerified : CodeExecution.Result compiled bundle CodeDigest.hash receivers :=",
        "  CodeExecution.verified instructionTrace callTargets",
    ]
    return "\n".join(lines), (*names, "callTargets", "callsVerified")


def inventory(images: Images) -> tuple[str, str]:
    rows, steps = [], []
    counts = dict.fromkeys(flow.BITS, 0)
    for owner, file in images.files.items():
        raw = bytes.fromhex(file["artifact_hex"])
        _, offset, _ = code_header.parse(raw)
        hits = []
        for pc, (word,) in enumerate(struct.iter_unpack("<I", raw[offset:])):
            code = flow.service(word)
            if code in counts:
                hits.append(f"({pc},{code})")
                counts[code] += 1
        rows.append(f'("{owner}",[{",".join(hits)}])')
        depth = ((len(raw)-offset)//4 - 1).bit_length()
        steps.append(f"  .cons {depth} (by decide +kernel) (")
    base = "\n".join([
        f"def operations : CodePhysical.Index := [{','.join(rows)}]",
        "theorem allOperations : CodePhysical.Rows compiled operations :=",
        *steps, "  .nil" + ")" * len(steps),
    ])
    proof = "\n".join([
        "theorem physicalSites : CodePhysical.Result compiled bundle CodeDigest.hash receivers",
        f"    operations {list(counts.values())} :=",
        "  CodePhysical.verified callsVerified allOperations (by decide +kernel) (by decide +kernel)",
    ])
    return base, proof


def windows(images: Images) -> tuple[str, str, tuple[str, ...]]:
    # A second distance certificate covers principal arguments. Keep
    # the nested site identities and their reachability labels intact.
    widths = {0x2c: 15, 0x22: 9, 0x23: 9, 0x20: 13}
    setup, proofs, claims = [], [], []
    for i, (owner, file) in enumerate(images.files.items()):
        raw = bytes.fromhex(file["artifact_hex"])
        _, offset, _ = code_header.parse(raw)
        size = (len(raw) - offset) // 4
        distance = [0] * size
        for pc, (word,) in enumerate(struct.iter_unpack("<I", raw[offset:])):
            width = widths.get(flow.service(word))
            if width is None:
                continue
            if pc < width or any(distance[pc-width:pc+1]):
                raise ValueError(f"{owner}: overlapping or truncated principal setup at byte PC {4 * pc}")
            distance[pc-width:pc+1] = range(width+1)
        labels = f"group{i}.labels,group{i}.marks.sites" if owner in DELEGATIONS else "0,[]"
        depth = (size - 1).bit_length()
        setup += [
            f"def window{i} : CodePassage.Marks := ⟨{flow.pack(distance):#x},{labels}⟩",
            f"theorem edges{i} : CodePassage.check (CodeImage.text raw{i}) window{i} {depth} = true :=",
            "  by decide +kernel",
        ]
        proofs.append(f"  .cons window{i} {depth} edges{i} (by decide +kernel) (")
        claims.append(f"edges{i}")
    proof = "\n".join([
        "theorem directFrames : CodePrincipal.Frames compiled operations :=",
        *proofs, "  .nil" + ")" * len(proofs),
        "theorem assetCalls : CodePrincipal.Result compiled bundle CodeDigest.hash receivers :=",
        "  CodePrincipal.verified physicalSites allOperations directFrames",
    ])
    return "\n".join(setup), proof, (*claims, "directFrames", "assetCalls")


def extend(source: str, images: Images, nodes: dict) -> tuple[str, str]:
    import code_digest
    parents = {owner: parent(images, nodes, owner) for owner in DELEGATIONS}
    children = sorted({p.child for p in parents.values()})
    raw = list(images.files.values())
    checks, theorems = evidence(images, parents)
    ops, result = inventory(images)
    setup, proof, claims = windows(images)
    source = "\n".join([
        "import SoraSwap.CodePrincipal", "import SoraSwap.CodeDigest", source,
        *(code_digest.declarations(i, bytes.fromhex(raw[i]["artifact_hex"])) for i in children),
        checks, ops, result,
        flow.access.theorem_audit((*[f"digest{i}" for i in children], *theorems,
                                   "allOperations", "physicalSites")),
        setup, proof, flow.access.theorem_audit(claims),
    ])
    count = sum(p.sites for p in parents.values())
    pairs = sum(p.pairs for p in parents.values())
    callers = sum(p.methods for p in parents.values())
    return source, (f"Lean checked {count} nested call sites, {pairs} paths from {callers} public "
                    f"methods and {len(children)} complete child artifact hashes. "
                    "Lean also verified the argument setup at every principal instruction.")
