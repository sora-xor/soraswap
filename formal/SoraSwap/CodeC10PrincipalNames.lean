/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalPackets

/-!
A resolver can map more than one identifier to the same ledger index.
Require each captured account and asset to use the spelling selected by
the reviewed source capture. The check is local to the observed rows.
-/
namespace SoraSwap.CodeC10PrincipalNames
open CodeC10PrincipalValue (Context Meaning)
open CodeC10PrincipalPackets (Spells Captured)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalBatch (Policy)
open CodeC10HostFrame (Request Value)
open CodePublicFrame (Names)
open SigningFiles (Bytes)

variable {n : Nat}

def agrees (c : Context n) (names : Names n) (raw : Bytes) : Bool :=
  match IdentifierFrame.parse c.profile raw with
  | some (.account bs) =>
    let text := Identifier.text c.chain (.account bs)
    (c.account text).any fun i => names.account i == text
  | some (.asset bs) =>
    let text := Identifier.text c.chain (.asset bs)
    (c.asset text).any fun i => names.asset i == text
  | _ => true

def canonical (c : Context n) (names : Names n) (rows : List (List Bytes)) :=
  rows.flatten.all (agrees c names)

def Matches (c : Context n) (names : Names n) (raw : Bytes) : Value n → Prop
  | .account i => ∃ bs, Identifier.Valid c.profile (.account bs) ∧
      raw = IdentifierFrame.envelope (.account bs) ∧
      c.account (Identifier.text c.chain (.account bs)) = some i ∧
      names.account i = Identifier.text c.chain (.account bs)
  | .asset i => ∃ bs, Identifier.Valid c.profile (.asset bs) ∧
      raw = IdentifierFrame.envelope (.asset bs) ∧
      c.asset (Identifier.text c.chain (.asset bs)) = some i ∧
      names.asset i = Identifier.text c.chain (.asset bs)
  | _ => True

variable {c : Context n} {names : Names n} {raw : Bytes} {v : Value n}
    {a : Visit} {s : CodeC10Guest.State} {is : List Nat} {vs : List (Value n)}
    {rows : List (List Bytes)} {row : List Bytes} {us : List Visit}
    {ms : List Policy} {rs : List (Request n)}

theorem matched (typed : Meaning c raw v) (ok : agrees c names raw) : Matches c names raw v := by
  cases typed with
  | account valid found =>
    have seen := IdentifierFrame.exact.mpr ⟨valid,rfl⟩
    refine ⟨_,valid,rfl,found,?_⟩
    simpa [agrees,seen,found] using ok
  | asset valid found =>
    have seen := IdentifierFrame.exact.mpr ⟨valid,rfl⟩
    refine ⟨_,valid,rfl,found,?_⟩
    simpa [agrees,seen,found] using ok
  | display | amount | domain => trivial

theorem atField (typed : Spells c a s is vs row)
    (all : ∀ b ∈ row, agrees c names b) :
    ∀ (i : Nat) v raw, vs[i]? = some v → row[i]? = some raw → Matches c names raw v := by
  induction typed with
  | nil => simp
  | cons head _ ih =>
    intro i v raw value found
    cases i with
    | zero =>
      cases Option.some.inj value
      cases Option.some.inj found
      exact matched head.2.2.2 (all _ List.mem_cons_self)
    | succ i =>
      exact ih (fun _ h => all _ (List.mem_cons_of_mem _ h)) i v raw value found

def Named (c : Context n) (names : Names n) (rs : List (Request n)) (rows : List (List Bytes)) :=
  ∀ (i : Nat) r vs row, rs[i]? = some r → CodeC10PrincipalPackets.values r = some vs →
    rows[i]? = some row → ∀ (j : Nat) v raw, vs[j]? = some v → row[j]? = some raw → Matches c names raw v

theorem named (data : Captured c us ms rs rows) (check : canonical c names rows) :
    Named c names rs rows := by
  intro i r vs row hit value packets
  obtain ⟨_,_,_,_,_,_,_,seen,_,_,_,_,typed,_,proof⟩ := data.indexed i r hit
  cases Option.some.inj (seen.symm.trans packets)
  cases Option.some.inj (typed.symm.trans value)
  exact atField proof fun b mem => List.all_eq_true.mp check b
    (List.mem_flatten.mpr ⟨_,List.mem_of_getElem? packets,mem⟩)

end SoraSwap.CodeC10PrincipalNames
