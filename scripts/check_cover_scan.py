"""Connect the one-based cover index and cursor to the checked expiry model."""
from __future__ import annotations

import re
from string import Template

import check_cover_execution as cover
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens

MODEL = ROOT / "formal/SoraSwap/CoverScan.lean"


def check(source: str, model: str):
    # Match every mutable body, including the eligibility predicate, pre-delete
    # tail read, swap, reverse index update and both cursor normalization sites.
    cover.check(source, cover.MODEL.read_text(), cover.CUSTODY.read_text())
    words = declarations(permission_tokens(source))["native_lifecycle_tick"][2]
    slot = words.index("tail_seen")
    limit = words[words.index("range") + 2]
    operators = {"<": "<", ">": ">", "<=": "≤", ">=": "≥"}
    if not limit.isdecimal() or words[slot+3] not in operators or words[slot+8] not in operators:
        raise ValueError("unexpected cover visit bound or cursor comparisons")
    projection = SCAN.substitute(before=operators[words[slot+3]], tail=operators[words[slot+8]], limit=limit)
    if (model.count("namespace Projection") != 1 or projection not in model
            or ELIGIBLE not in model or VISIT not in model):
        raise ValueError("review the cover index, expiry and visit projection")


SCAN = Template("""namespace Projection

def erase (b : Table) (i : Nat) : Table :=
  { count := b.count - 1
    slot := fun j => if j = b.count then 0 else if j = i then b.slot b.count else b.slot j
    index := fun id => if id = b.slot i then 0 else if id = b.slot b.count then i else b.index id }

def normal (last cursor : Nat) :=
  if cursor < 1 ∨ cursor > last then 1 else cursor

def bump (first cursor last : Nat) (drop : Bool) :=
  if drop then
    if cursor $before first ∧ last $tail first then cursor + 1 else cursor
  else cursor + 1

structure Result where
  table : Table
  cursor : Nat
  visits : List Nat

def scan (expire : Nat → Bool) (first : Nat) : Nat → Table → Nat → Result
  | 0, b, cursor => ⟨b, cursor, []⟩
  | fuel + 1, b, cursor =>
    let id := b.slot cursor
    let drop := expire id
    let next := if drop then erase b cursor else b
    let after := normal next.count (bump first cursor b.count drop)
    let result := scan expire first fuel next after
    { result with visits := id :: result.visits }

def tick (expire : Nat → Bool) (limit cursor : Nat) (b : Table) : Result :=
  let first := normal b.count cursor
  scan expire first (min $limit (min limit b.count)) b first

end Projection""")
ELIGIBLE = """def eligible (k : Controls n) (now : Nat) (s : State n) (id : Nat) : Bool :=
  match lookup s id with
  | none => false
  | some x => decide (expirable k now x)

"""
VISIT = """def visit (c : Config n) (k : Controls n) (now : Nat) (s : State n) (id : Nat) :=
  applyCall c k (fun _ _ => false) s c.vault now (.expire id)

"""


if __name__ == "__main__":
    check(cover.CONTRACT.read_text(), MODEL.read_text())
    print("Cover live-index movement, cursor and expiry match the Lean projection")
