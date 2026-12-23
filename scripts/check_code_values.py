# SPDX-License-Identifier: Apache-2.0
"""Propose sparse symbolic facts for Lean. No Python result is a proof.

Propagate only definitely known words, then work backwards from the
required locations and from any branch pruned by a known condition.
Lean decodes the original image and checks every proposed fact and edge.
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from itertools import product
import struct

import check_code_flow as flow
import code_header

Word = tuple
Location = tuple
State = dict[Location, Word]


@dataclass(frozen=True)
class Activation:
    entry: int
    reads: tuple[int, ...]
    goals: dict[int, tuple[int | str, ...]]
    optional: tuple[int, ...] = ()


# Keys identify the instruction immediately before which a value is
# needed. Suffixes on indirect reads denote byte offsets. The independent
# inventory and expressions are defined in Lean.
ACTIVATIONS = {
    "vaults.manager": (
        Activation(42, (270, 306, 342, 382), {409: ("r3+8", 5, "s32")}, (270, 306)),
        Activation(765, (811, 847, 883), {927: (4, 8, "s24"), 952: (6, "s24")}),
        Activation(2197, (2377,), {2404: ("r5+8", 9)}),
    ),
    "rwa.market": (
        Activation(129, (207, 255, 292), {346: (8, "s24", 4)}, (207,)),
        Activation(1219, (1404,), {1559: ("s48", "s32")}),
        Activation(2215, (2360, 2457, 2497, 2537, 2577),
                   {2606: ("s48", "s56", "s72+8"), 2634: ("s64", "s24")}, (2360,)),
        Activation(681, (734,), {766: ("out",)}, (734,)),
    ),
    "bridge.sccp_bridge": (
        Activation(1676, (), {2001: (9, 6, 8)}),
        Activation(2263, (), {2681: ("s24", 4, 8)}),
        Activation(4087, (4109,), {4147: ("out",)}, (4109,)),
    ),
    "n3x.n3x_hub": (
        Activation(183, (), {251: ("s24",), 276: (9,), 315: (8,), 354: (7,)}),
        Activation(580, (), {678: (24, 23), 717: (24, 9), 756: (24, 8)}),
        Activation(805, (), {900: (24,), 939: (23,), 978: (9,), 1012: ("s24",)}),
    ),
}


def image(raw: bytes) -> tuple[list[int], dict[int, int]]:
    _, offset, _ = code_header.parse(raw)
    words = [x for x, in struct.iter_unpack("<I", raw[offset:])]
    base = 57 + int.from_bytes(raw[53:57], "little")
    count = int.from_bytes(raw[base+4:base+8], "little")
    literals = {}
    for i, (entry,) in enumerate(struct.iter_unpack("<Q", raw[base+16:base+16+8*count])):
        kind, pos = divmod(entry, 1 << 56)
        if kind == 1:
            literals[i] = int.from_bytes(raw[base+pos:base+pos+8], "little")
    return words, literals


def register(i):
    return ("reg", i)


def stack(off):
    return ("stack", off)


def num(n):
    return ("num", n)


def address(base, off):
    if base[0] == "frame":
        n = base[1] + (off if off < 128 else off - 256)
        if n >= 0:
            return stack(n)
    if base[0] == "box" and off in (0, 8):
        return ("heap", base[1], off)
    if base[0] == "output" and off < 128:
        return ("out", off)
    raise KeyError


def zero(word):
    if word[0] == "num":
        return word[1] == 0
    if word[0] == "raw" and word[2] is not None:
        return not word[2]
    raise KeyError


def equal(x, y):
    if x == num(0):
        return zero(y)
    if y == num(0):
        return zero(x)
    if x[0] == y[0] == "num":
        return x == y
    raise KeyError


def as_kind(word, kind):
    if word[0] != kind:
        raise KeyError
    return word[1]


class Transfer:
    """Recover output values and the input facts used for each result."""
    def __init__(self, words, literals, marks, pc, state):
        if not 0 <= pc < len(words):
            raise ValueError(f"activation leaves the image at {pc}")
        self.pc = pc
        self.w = words[pc]
        self.b, self.a, self.d, self.op = self.w.to_bytes(4, "little")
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
        if ptr[0] == "table" and offset < 128 and offset % 8 == 0:
            return ("param", offset // 8)
        if ptr[0] == "unpack" and ptr[2][0] == "raw" and offset == 8:
            return ("value", ptr[1], ptr[2][1])
        return self.read(address(ptr, offset))

    def edges(self):
        if self.w >> 16 == 0x4601:
            return (self.pc+1,)
        edges = flow.outgoing(self.pc, self.w)
        if self.op in (0x40, 0x41):
            try:
                branch = equal(self.reg(self.d), self.reg(self.a)) == (self.op == 0x40)
            except KeyError:
                self.used.clear()
            else:
                return (edges[1] if branch else self.pc+1,)
        return edges

    def compute(self):
        if self.op == 0x34:
            return ("lit", self.w % 65536)
        if self.op == 0x35:
            return num(self.literals[self.w % 65536])
        a = self.reg(self.a)
        if self.op == 0x30:
            return self.load(a, self.b)
        if self.op == 1 or self.op == 32 and self.b < 128:
            add = self.b if self.op == 32 else as_kind(self.reg(self.b), "num")
            if not add:
                return a
            if a[0] == "num":
                return num((a[1] + add) % (1 << 64))
            if a[0] == "frame" and a[1] + add < 1 << 64:
                return ("frame", a[1] + add)
        if self.op in (0x0e, 0x0f):
            return num(int(equal(a, self.reg(self.b)) == (self.op == 0x0e)))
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
        if self.w == 0x62010035 and self.reg(12) == num(1):
            return ("encode", as_kind(a, "lit"), self.load(self.reg(11), 0))
        if self.w == 0x62010036:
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
                target = flow.outgoing(self.pc, self.w)[0]
                return ("result", target, size, (key[1]-start)//8, args)
        return self.read(key)

    def post(self, key):
        if self.w >> 16 == 0x4601:
            return self.call(key)
        if self.op in (0x60, 0x62):
            if key == register(10):
                return self.host()
            if key[0] == "reg" and 10 < key[1] <= 15:
                raise KeyError
            if key[0] == "heap" and key[1] == self.pc and self.w == 0x600000F0:
                raise KeyError
        elif self.op == 0x31 and key[0] != "reg":
            dest = address(self.reg(self.d), self.b)
            if dest[-1] % 8 or key[-1] % 8:
                raise KeyError
            if key == dest:
                return self.reg(self.a)
        elif self.op < 0x40 and self.op != 0x31 and key == register(self.d):
            return self.compute()
        return self.read(key)

    def candidates(self):
        keys = set(self.state)
        if self.op == 0x31:
            try:
                keys.add(address(self.reg(self.d), self.b))
            except KeyError:
                pass
        elif self.op < 0x40:
            keys.add(register(self.d))
        elif self.op in (0x60, 0x62):
            keys.add(register(10))
        elif self.w >> 16 == 0x4601:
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
    return act.entry + (1 if words[act.entry] >> 24 == 32 else 2)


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


def render(term):
    if isinstance(term, tuple):
        tag, *args = term
        return f"(.{tag} {' '.join(map(render, args))})" if args else f".{tag}"
    if isinstance(term, bool):
        return "(some true)" if term else "(some false)"
    if term is None:
        return "none"
    return str(term)


def tree(name, rows):
    # Share identical rows and split the definition into small subtrees
    # so that every kernel reduction sees a balanced lookup tree.
    lines = []
    values = {}

    def branch(items):
        if not items:
            return ".empty"
        mid = len(items)//2
        pc, facts = items[mid]
        key = tuple(facts)
        if not key:
            fs = "[]"
        elif key in values:
            fs = values[key]
        else:
            fs = values[key] = f"{name}f{pc}"
            contents = ",".join(f"({render(loc)},{render(word)})" for loc, word in key)
            lines.append(f"def {fs} : CodeFacts.Facts := [{contents}]")
        term = f".node {pc} {fs} {branch(items[:mid])} {branch(items[mid+1:])}"
        if len(items) < 16:
            return f"({term})"
        label = f"{name}n{pc}"
        lines.append(f"def {label} : CodeValues.Tree := {term}")
        return label

    root = branch(list(rows.items()))
    lines.append(f"def {name} : CodeValues.Tree := {root}")
    return "\n".join(lines)


def modes(act: Activation):
    mandatory = sorted(set(act.reads) - set(act.optional))
    for flags in product((True, False), repeat=len(act.optional)):
        yield False, {**dict.fromkeys(mandatory, True), **dict(zip(act.optional, flags, strict=True))}
    for pc in mandatory:
        yield True, {pc: False}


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
            visits.append("(CodeWalk.checked (routes := []) (by decide +kernel))")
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
            f"def activation{i} : CodePolicy.Loaded := ⟨raw{i},roots{i},certified{i}⟩",
            f"theorem {name} : CodeTrack.Images activation{i} (CodeTrack.selected activation{i}) :=",
            f"  {body}",
            f"def routesToValues{i} : List CodeWalk.Route := [{','.join(paths)}]",
            f"theorem reachable{i} : CodeWalk.Reachable activation{i} :=",
            f"  CodeWalk.checked (routes := routesToValues{i}) (by decide +kernel)",
        ])
    chain = ".nil"
    for proof in reversed(proofs):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem earlierValues : CodeTrack.All compiled := {chain}")
    chain = ".nil"
    for proof in reversed(visits):
        chain = f".cons {proof} ({chain})"
    definitions.append(f"theorem reachableValues : CodeWalk.All compiled := {chain}")
    return "\n".join(definitions), (*names, "earlierValues", "reachableValues")
