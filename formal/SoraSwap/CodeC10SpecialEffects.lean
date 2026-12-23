/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SpecialExecution
import SoraSwap.CodeMoveDecode
import SoraSwap.CodeMoveLedger

/-! Read the transfer registers at the C10 payment PC. Resolve symbolic
accounts, assets and quantities with the same host that supplied the
flags. No fallback value is allowed for a failed lookup or conversion. -/
namespace SoraSwap.CodeC10SpecialEffects
open CodeC10Special (Bundle Verified kinds interpret site trace finish checks packet token units executed)
open CodeC10Policy (Loaded)
open CodeMoveSpec hiding kinds
open CodeMoveMachine (Packet Result)
open CodeMoveDecode (account asset quantity payment proposal)
open Ledger (Op)

variable {n : Nat} {h g : Host} {c : Call n} {files : List Loaded} {k : Kind}

def select (files : List Loaded) (k : Kind) :=
  files.find? fun x => x.file.owner == (site k).owner

def observe (files : List Loaded) (h : Host) (c : Call n) : Option Result := do
  guard (c.kind ∈ kinds)
  let x ← select files c.kind
  interpret x.file c.kind (flags h c)

theorem chosen (ok : Bundle files) (mem : k ∈ kinds) :
    ∃ x ∈ files, select files k = some x ∧ Verified x.file k := by
  obtain ⟨y,member,image⟩ := ok.present k mem
  cases e : select files k with
  | none => exact False.elim (List.find?_eq_none.mp e y member (beq_iff_eq.mpr image.owner))
  | some x =>
    have hit := List.mem_of_find?_eq_some e
    have name := List.find?_some e
    exact ⟨x,hit,rfl,ok.all k mem x hit (beq_iff_eq.mp name)⟩

theorem observed (ok : Bundle files) (mem : c.kind ∈ kinds) (h : Host) :
    observe files h c = some (trace c.kind (flags h c)) := by
  obtain ⟨x,_,found,image⟩ := chosen ok mem
  simp [observe,guard,mem,found,executed image]

def decode (h : Host) (c : Call n) (p : Packet) : Option (Op n) := do
  guard (p.scope = .raw 0 ∧ p.pc = (site c.kind).transfer)
  let src ← account c p.source
  let dst ← account c p.destination
  let a ← asset h c p.asset
  let q ← quantity h c p.amount
  return ⟨a,.transfer src dst q⟩

def effects (h : Host) (c : Call n) (r : Result) : Option (List (Op n)) :=
  match r.final, r.log.filterMap payment with
  | .returned, [] => some []
  | .returned, [p] => (decode h c p).map (fun o => [o])
  | _, _ => none

def dispatch (files : List Loaded) (h : Host) (c : Call n) :=
  (observe files h c).bind (effects h c)

theorem resolved (yes : outcome h c = .send) :
    decode h c (packet c.kind) = some (op h c) := by
  have a : asset h c (token c.kind) = some (selected h c) := by
    cases k : c.kind
    case margin => exact (margin_send k yes).2.2.1
    all_goals simp [token, asset, selected, k]
  have q : quantity h c (units c.kind) = some (amount h c) := by
    by_cases k : c.kind = .perps
    · simp only [units, k, ↓reduceIte, quantity]
      exact (perps_send k yes).2.2.1
    · simp [units, k, quantity, amount]
  simp [packet, decode, account, a, q, op, guard]

theorem no_payment (k : Kind) (b : Flags) : (checks k b).filterMap payment = [] := by
  obtain ⟨p,d,a,v,f,x⟩ := b
  revert p d a v f x
  cases k <;> decide +kernel

theorem decoded (h : Host) (c : Call n) :
    effects h c (trace c.kind (flags h c)) = proposal h c := by
  unfold trace
  change effects h c (finish _ _ (outcome h c)) = _
  unfold proposal
  cases e : outcome h c with
  | send => simp [finish,effects,List.filterMap_append,no_payment,List.filterMap_cons,payment,resolved e]
  | skip | reject => simp [finish,effects,List.filterMap_append,no_payment]

theorem dispatched (ok : Bundle files) (mem : c.kind ∈ kinds) (h : Host) :
    dispatch files h c = proposal h c := by
  rw [dispatch,observed ok mem]
  exact decoded h c

theorem isolated (ok : Bundle files) (mem : c.kind ∈ kinds)
    (same : CodeMoveLedger.Reads h g c) : dispatch files h c = dispatch files g c := by
  obtain ⟨decision,opEq⟩ := CodeMoveLedger.reads same
  rw [dispatched ok mem,dispatched ok mem,proposal,proposal,← decision]
  cases decision : outcome h c <;> simp [opEq,decision]

end SoraSwap.CodeC10SpecialEffects
