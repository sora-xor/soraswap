# SPDX-License-Identifier: Apache-2.0
"""Propose sparse C10 activation facts and positive paths for Lean.

Every instruction boundary keeps only facts shared by all incoming
states. Backwards slicing retains the facts needed for goals and pruned
branches. The kernel checks the independent recipes, every edge and each
proposed path against the actual image.
"""
from __future__ import annotations

from collections import deque
import struct

import c10_header
import check_c10 as flow
# Representation, equality, presence enumeration and tree rendering are
# format-independent. Instruction decoding and memory addressing are C10.
from check_code_values import (Activation, as_kind, equal, modes, num,
                               register, stack, tree)


# Word PCs of frame allocation, state reads, and selection starts or
# private returns. The last tuple gives reads with fallback expressions.
# Registers, stack and indirect locations correspond to the C10 catalog.
ACTIVATIONS = {
    "vaults.manager": (
        Activation(42, (243, 274, 305, 340), {365: ("r3+8", 5, "s32")}, (243, 274)),
        Activation(700, (744, 779, 814), {919: (4, 8, "s32"), 944: (6, "s32")}),
        Activation(2169, (2343,), {2368: ("r5+8", 9)}),
    ),
    "rwa.market": (
        Activation(127, (196, 242, 277), {323: (8, "s24", 4)}, (196,)),
        Activation(1179, (1332,), {1483: ("s56", "s32")}),
        Activation(2062, (2181, 2261, 2296, 2331, 2366),
                   {2393: ("s48", "s56", "s72+8"), 2421: ("s64", "s24")}, (2181,)),
        Activation(657, (710,), {740: ("out",)}, (710,)),
    ),
    "bridge.sccp_bridge": (
        Activation(1616, (), {1890: (9, 6, 8)}),
        Activation(2150, (), {2519: ("s24", 4, 8)}),
        Activation(3880, (3902,), {3938: ("out",)}, (3902,)),
    ),
    "n3x.n3x_hub": (
        Activation(234, (), {291: (23, "s24"), 315: (23, 9), 353: (23, 8), 391: (23, 7)}),
        Activation(616, (), {713: (24, 23), 751: (24, 9), 789: (24, 8)}),
        Activation(838, (), {934: (8, 24), 972: (8, 23), 1010: (8, 9), 1044: (8, "s24")}),
    ),
}


def image(raw: bytes) -> tuple[list[int], dict[int, int | None]]:
    """Keep the validated pointer indices distinct from scalar constants."""
    _, offset, _ = c10_header.parse(raw)
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    base = 56 + int.from_bytes(raw[52:56], "little")
    count, = struct.unpack_from("<I", raw, base + 4)
    literals = {}
    for i, entry in enumerate(struct.unpack_from(f"<{count}Q", raw, base + 16)):
        kind, pos = divmod(entry, 1 << 56)
        literals[i] = None if kind == 0 else struct.unpack_from("<Q", raw, base + pos)[0]
    return words, literals


def address(base, off):
    if base[0] == "frame" and 0 <= base[1] + off < 1 << 64:
        return stack(base[1] + off)
    if base[0] == "box" and off in (0, 8):
        return ("heap", base[1], off)
    if base[0] == "output" and off >= 0:
        return ("out", off)
    raise KeyError


class Transfer:
    """Record the input dependencies of each computed register or memory slot."""
    def __init__(self, words, literals, marks, pc, state):
        if not 0 <= pc < len(words):
            raise ValueError(f"activation leaves the image at {pc}")
        self.pc = pc
        self.w = w = words[pc]
        self.op = w >> 24
        self.rd = (w >> 19) & 31
        self.rs1 = (w >> 14) & 31
        self.rs2 = (w >> 9) & 31
        self.off = flow.signed(w, 14)
        self.is_call = (self.op == 0x46 and self.rd == 1) or self.op == 0x4b
        self.edges_raw = flow.outgoing(pc, w)
        if w == 0x600000a9:
            raise ValueError(f"nested call at {pc} needs an explicit output buffer model")
        if ((self.op == 0x48 and w != 0x48004000) or
                (self.op > 0x4b and self.op != 0x60) or any(i < 0 for i in self.edges_raw)):
            raise ValueError(f"invalid C10 control instruction at {pc}")
        self.state = state
        self.literals = literals
        self.present = marks.get(pc)
        self.used = set()

    def read(self, key):
        self.used.add(key)
        return self.state[key]

    def reg(self, r):
        return self.read(register(r)) if r else num(0)

    def load(self, ptr, offset):
        if ptr[0] == "table" and offset >= 0 and offset % 8 == 0:
            return ("param", offset // 8)
        if ptr[0] == "unpack" and ptr[2][0] == "raw" and offset == 8:
            return ("value", ptr[1], ptr[2][1])
        return self.read(address(ptr, offset))

    def edges(self):
        if self.is_call:
            return (self.pc+1,)
        if self.op in (0x40, 0x41):
            try:
                branch = equal(self.reg(self.rd), self.reg(self.rs1)) == (self.op == 0x40)
            except KeyError:
                self.used.clear()
            else:
                return (self.edges_raw[int(branch)],)
        return self.edges_raw

    def compute(self):
        if self.op in (0x34, 0x35):
            i = self.w & 0xffff
            scalar = self.literals[i]
            if self.op == 0x34 and scalar is None:
                return ("lit", i)
            if self.op == 0x35 and scalar is not None:
                return num(scalar)
            raise KeyError
        a = self.reg(self.rs1)
        if self.op == 0x30:
            return self.load(a, self.off)
        if self.op == 1 or self.op == 0x20 and self.off >= 0:
            add = self.off if self.op == 0x20 else as_kind(self.reg(self.rs2), "num")
            if not add:
                return a
            if a[0] == "num":
                return num((a[1] + add) % (1 << 64))
            if a[0] == "frame" and a[1] + add < 1 << 64:
                return ("frame", a[1] + add)
        if self.op in (0x0e, 0x0f):
            return num(int(equal(a, self.reg(self.rs2)) == (self.op == 0x0e)))
        raise KeyError

    def host(self):
        if self.w == 0x600000A4:
            return ("authority",)
        if self.w == 0x60000050 and self.present is False:
            return num(0)
        a = self.reg(10)
        if self.w == 0x60000050:
            return ("raw", a, self.present)
        if self.w == 0x60000056:
            return ("path", as_kind(a, "lit"), self.reg(11))
        if self.w == 0x60010035 and self.reg(12) == num(1):
            return ("encode", as_kind(a, "lit"), self.load(self.reg(11), 0))
        if self.w == 0x60010036:
            return ("unpack", as_kind(a, "lit"), self.reg(11))
        if self.w == 0x600000F0 and a == num(16):
            return ("box", self.pc)
        raise KeyError

    def call(self, key):
        if key[0] == "reg":
            if key[1] in (*range(2, 10), 23, 24, 31):
                return self.read(key)
            raise KeyError
        if key[0] == "stack":
            start = as_kind(self.reg(12), "frame")
            size = as_kind(self.reg(13), "num")
            if start % 8 or key[1] % 8:
                raise KeyError
            if start <= key[1] < start + size*8:
                n = as_kind(self.reg(11), "num")
                if n > 8:
                    raise KeyError
                args = num(0)
                for j in reversed(range(n)):
                    args = ("pair", self.read(stack(as_kind(self.reg(10), "frame")+8*j)), args)
                target = self.edges_raw[0]
                return ("result", target, size, (key[1]-start)//8, args)
        return self.read(key)

    def post(self, key):
        if self.is_call:
            return self.call(key)
        if self.op == 0x60:
            if key == register(10):
                return self.host()
            if key[0] == "reg" and 10 < key[1] <= 15:
                raise KeyError
            if key[0] == "heap" and key[1] == self.pc and self.w == 0x600000f0:
                raise KeyError
        elif self.op == 0x31 and key[0] != "reg":
            # C10 STORE packs the value before the base.
            dest = address(self.reg(self.rs1), self.off)
            if dest[-1] % 8 or key[-1] % 8:
                raise KeyError
            if key == dest:
                return self.reg(self.rd)
        elif self.op < 0x40 and self.op != 0x31 and key == register(self.rd):
            return self.compute()
        return self.read(key)

    def candidates(self):
        keys = set(self.state)
        if self.op == 0x31:
            try:
                keys.add(address(self.reg(self.rs1), self.off))
            except KeyError:
                pass
        elif self.op < 0x40:
            keys.add(register(self.rd))
        elif self.op == 0x60:
            keys.add(register(10))
        elif self.is_call:
            try:
                start = as_kind(self.reg(12), "frame")
                size = as_kind(self.reg(13), "num")
                if size <= 16:
                    keys.update(stack(start+8*i) for i in range(size))
            except KeyError:
                pass
        return keys


def required(state, spec):
    if spec == "out":
        return [("out", 0)]
    if isinstance(spec, int):
        return [register(spec)]
    base, _, offset = spec.partition("+")
    key = (register if base.startswith("r") else stack)(int(base[1:]))
    return [key, address(state[key], int(offset))] if offset else [key]


def entry_pc(words: list[int], act: Activation) -> int:
    if not 0 <= act.entry < len(words):
        raise ValueError(f"missing frame allocation at {act.entry}")
    w = words[act.entry]
    if w >> 14 != 0x20ffc000 >> 14 or flow.signed(w, 14) >= 0:
        raise ValueError(f"expected negative ADDI r31,r31 at {act.entry}")
    if any(not 0 <= pc < len(words) or words[pc] != 0x60000050 for pc in act.reads):
        raise ValueError(f"missing reviewed state read for activation {act.entry}")
    return act.entry + 1


def infer(words, literals, act: Activation, marks: dict[int, bool], *, rejected=False):
    start = entry_pc(words, act)
    states = {start: {register(10): ("table",), register(12): ("output",), register(31): ("frame", 0)}}
    waiting = deque([start])
    records = {}
    while waiting:
        i = waiting.popleft()
        t = Transfer(words, literals, marks, i, states[i])
        edges = t.edges()
        candidates = t.candidates()
        # Keep known address facts alongside the branch facts, but probing
        # a possible store/call destination may have read an unknown base.
        inputs = t.used.intersection(t.state)
        outputs, deps = {}, {}
        for key in candidates:
            t.used = set()
            try:
                outputs[key] = t.post(key)
            except KeyError:
                continue
            deps[key] = t.used
        records[i] = (edges, inputs, deps)
        for j in edges:
            if j in states:
                old = states[j]
                merged = {k: v for k, v in old.items() if outputs.get(k) == v}
                if old == merged:
                    continue
                states[j] = merged
            else:
                states[j] = outputs
            waiting.append(j)
    need = {i: set(inputs) for i, (_, inputs, _) in records.items()}
    if rejected and states.keys() & act.goals.keys():
        raise ValueError(f"mandatory read failure can reach the selection in {act.entry}")
    for i, goals in (() if rejected else act.goals.items()):
        if i not in states:
            raise ValueError(f"no symbolic path from {start} to {i}")
        for goal in goals:
            try:
                locations = required(states[i], goal)
            except KeyError as exc:
                raise ValueError(f"unknown address at {i} for {goal}") from exc
            for key in locations:
                if key not in states[i]:
                    raise ValueError(f"no symbolic value at {i} for {goal}")
                need[i].add(key)
    changed = True
    while changed:
        changed = False
        for i in reversed(records):
            edges, _, deps = records[i]
            before = len(need[i])
            for j in edges:
                for key in need[j]:
                    need[i].update(deps[key])
            changed |= len(need[i]) > before
    return {i: [(k, states[i][k]) for k in sorted(need[i])] for i in sorted(states)}


def witness(words, literals, start: int, marks: dict[int, bool], goal: int) -> list[int]:
    initial = {register(10): ("table",), register(12): ("output",), register(31): ("frame", 0)}
    waiting = [(start, initial, [])]
    seen = set()
    while waiting:
        pc, state, path = waiting.pop()
        if pc in path[:-1] or pc == start and path:
            raise ValueError(f"cyclic activation at {pc}")
        if pc == goal:
            return path
        key = (pc, frozenset(state.items()))
        if key in seen:
            continue
        seen.add(key)
        t = Transfer(words, literals, marks, pc, state)
        outputs = {}
        for k in t.candidates():
            try:
                outputs[k] = t.post(k)
            except KeyError:
                pass
        for j in t.edges():
            waiting.append((j, outputs, path + [j]))
    raise ValueError(f"missing symbolic path from {start} to {goal}")


def certificates(images) -> tuple[str, tuple[str, ...]]:
    definitions, names, proofs, visits = [], [], [], []
    for i, (owner, image_data) in enumerate(images.files.items()):
        if owner not in ACTIVATIONS:
            proofs.append(".nil")
            visits.append("(CodeC10Walk.checked (routes := []) (by decide +kernel))")
            continue
        words, numbers = image(bytes.fromhex(image_data["artifact_hex"]))
        rows = []
        paths = []
        for j, act in enumerate(ACTIVATIONS[owner]):
            trees = []
            entry = entry_pc(words, act)
            for k, (rejected, marks) in enumerate(modes(act)):
                name = f"flow{i}a{j}m{k}"
                facts = infer(words, numbers, act, marks, rejected=rejected)
                definitions.append(tree(name, facts))
                trees.append(name)
                if not rejected:
                    cases = "[" + ",".join(f"({pc},{str(flag).lower()})" for pc, flag in marks.items()) + "]"
                    for goal in act.goals:
                        path = witness(words, numbers, entry, marks, goal)
                        paths.append(f"({entry},{cases},{goal},{path})")
            chain = ".nil"
            for name in reversed(trees):
                chain = f".cons {name} (by decide +kernel) (\n    {chain})"
            rows.append(chain)
        body = ".nil"
        for row in reversed(rows):
            body = f".cons (by decide +kernel) ({row}) (\n  {body})"
        name = f"tracked{i}"
        names.append(name)
        proofs.append(name)
        visits.append(f"reachable{i}")
        names.append(f"reachable{i}")
        definitions.extend([
            f"def activation{i} : CodeC10Policy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
            f"theorem {name} : CodeC10Track.Images activation{i} (CodeC10Track.selected activation{i}) :=",
            f"  {body}",
            f"def routesToValues{i} : List CodeC10Walk.Route := [{','.join(paths)}]",
            f"theorem reachable{i} : CodeC10Walk.Reachable activation{i} :=",
            f"  CodeC10Walk.checked (routes := routesToValues{i}) (by decide +kernel)",
        ])
    chain = ".nil"
    for proof in reversed(proofs):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem earlierValues : CodeC10Track.All compiled := {chain}")
    chain = ".nil"
    for proof in reversed(visits):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem reachableValues : CodeC10Walk.All compiled := {chain}")
    return "\n".join(definitions), (*names, "earlierValues", "reachableValues")
