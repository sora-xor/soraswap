/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountArithmetic

/-! One fill reads one input amount and fee rate. The two input payments
    must share those reads even if the fee recipient is the solver. -/
namespace SoraSwap.AmountConsistency
open AssetPath (Site)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetValues (Value)
open Ledger (Op Asset)
open AmountFormula (qty whole solver)

def root := "intents.settlement_router.fill_intent"

inductive Leg where
  | output | net | fee
  deriving DecidableEq

def label (fs : List AssetBinding.Function) (s : Site) : Option Leg := do
  let b ← AssetBinding.bind fs s
  guard (b.root = root ∧ b.write.kind = .transfer)
  match AmountFormula.select b with
  | some (_, .solver fee) => return if fee then .fee else .net
  | none =>
    let f ← AssetFrame.locate b "amount"
    guard (f.name = root ∧ f.expr = "amount_out")
    return .output
  | _ => none

structure Header (n : Nat) where
  id : String
  actor : Fin n
  owner : Fin n
  custody : Fin n
  fees : Fin n
  input : Asset
  output : Asset
  delivered : Nat

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {ss : List Site}
  {ops : List (Op n)} {fs : List AssetBinding.Function}

def header (ρ : Resolution n) (t : Ticket) : Option (Header n) := do
  let some (.name id) := MapRead.argument t "intent_id" | none
  let delivered ← qty (MapRead.argument t "amount_out")
  let actor ← ρ.account (← t.fields "authority")
  let get := fun name => (ρ.storage.mapAt t.address name (.name id)).join
  let some (.account recipient) := get "IntentOwner" | none
  let some (.asset base) := get "IntentInputAsset" | none
  let some (.asset quote) := get "IntentOutputAsset" | none
  let input ← ρ.asset base
  let output ← ρ.asset quote
  let owner ← ρ.account recipient
  let custody ← ρ.storage.accountAt t.address "RouterCustodyAccount"
  let fees ← ρ.storage.accountAt t.address "RouterFeeAccount"
  let scale := ρ.storage.scale output
  guard (input ≠ output ∧ custody ≠ actor ∧ custody ≠ fees ∧ 0 < delivered ∧
    scale ≤ 28 ∧ 10 ^ (28 - scale) ∣ delivered)
  return ⟨id,actor,owner,custody,fees,input,output,delivered⟩

def start (h : Header n) : Nat := if h.actor = h.owner then 0 else 1

def transfers (h : Header n) (net fee : Nat) : List (Op n) :=
  (if h.actor = h.owner then [] else [⟨h.output,.transfer h.actor h.owner h.delivered⟩]) ++
  (if net = 0 then [] else [⟨h.input,.transfer h.custody h.actor net⟩]) ++
  (if fee = 0 then [] else [⟨h.input,.transfer h.custody h.fees fee⟩])

def legs (h : Header n) (net fee : Nat) : List (Option Leg) :=
  (if h.actor = h.owner then [] else [some .output]) ++
  (if net = 0 then [] else [some .net]) ++ (if fee = 0 then [] else [some .fee])

/-- assert_intent_complete requires both entries, including a zero fee rate. -/
def read (ρ : Resolution n) (t : Ticket) (len : Nat) (id : String) (j : Nat) :
    Option (Nat × Nat) :=
  if j < len then do
    let get := fun label => (ρ.storage.amountAt t t.address label (.name id) j).join
    return (← qty (get "IntentAmountIn"), ← whole (get "IntentSolverFeeBps"))
  else none

def check (fs : List AssetBinding.Function) (ss : List Site) (ops : List (Op n))
    (h : Header n) (scale : Nat) (cell : Nat → Option (Nat × Nat)) : Bool :=
  (cell (start h)).any fun pair =>
    let x := pair.1
    let b := pair.2
    (solver x b scale false).any fun net =>
      (solver x b scale true).any fun fee =>
        decide (0 < x ∧ ss.map (label fs) = legs h net fee ∧ ops = transfers h net fee) &&
          (List.range ss.length).all fun j => decide (start h ≤ j → cell j = some (x,b))

def accepts (fs : List AssetBinding.Function) (ρ : Resolution n) (t : Ticket)
    (ss : List Site) (ops : List (Op n)) : Bool :=
  if t.signature.root = root then
    (header ρ t).any fun h =>
      check fs ss ops h (ρ.storage.scale h.input) (read ρ t ss.length h.id)
  else true

theorem accepts_congr (acct : ρ.account = τ.account) (coin : ρ.asset = τ.asset)
    (acctAt : ρ.storage.accountAt = τ.storage.accountAt) (mapAt : ρ.storage.mapAt = τ.storage.mapAt)
    (scale : ∀ a, ρ.storage.scale a = τ.storage.scale a)
    (cells : ∀ j, j < ss.length → ∀ name key, ρ.storage.amountAt t t.address name key j =
      τ.storage.amountAt t t.address name key j) :
    accepts fs ρ t ss ops = accepts fs τ t ss ops := by
  have one : header ρ t = header τ t := by simp only [header,acct,coin,acctAt,mapAt,scale]
  have both : read ρ t ss.length = read τ t ss.length := by
    funext id j
    by_cases pos : j < ss.length
    · simp only [read,cells j pos]
    · simp [read,pos]
  simp only [accepts,one,both,scale]

def Backed (ρ : Resolution n) (t : Ticket) (id : String) (j x b : Nat) : Prop :=
  ρ.storage.amountAt t t.address "IntentAmountIn" (.name id) j = some (some (.quantity x)) ∧
  ρ.storage.amountAt t t.address "IntentSolverFeeBps" (.name id) j = some (some (.integer b))

theorem backed {len j x b : Nat} {id : String} (hit : read ρ t len id j = some (x,b)) :
    j < len ∧ Backed ρ t id j x b := by
  have joined (w : Option (Option Value)) (z : Value) : w.join = some z ↔ w = some (some z) := by
    cases w <;> simp
  by_cases pos : j < len
  · simp [read,pos,Option.bind_eq_some_iff,AmountArithmetic.qty_iff,
      AmountArithmetic.whole_iff,joined] at hit
    exact ⟨pos,hit⟩
  · simp [read,pos] at hit

def Conserved (fs : List AssetBinding.Function) (ρ : Resolution n) (t : Ticket)
    (ss : List Site) (ops : List (Op n)) : Prop :=
  ∃ h x b net fee, header ρ t = some h ∧ 0 < x ∧
    solver x b (ρ.storage.scale h.input) false = some net ∧
    solver x b (ρ.storage.scale h.input) true = some fee ∧ net + fee = x ∧
    ss.map (label fs) = legs h net fee ∧ ops = transfers h net fee ∧
    ss.length = ops.length ∧ start h < ops.length ∧
    ∀ j, start h ≤ j → j < ops.length → Backed ρ t h.id j x b

theorem conserved (hit : t.signature.root = root) (ok : accepts fs ρ t ss ops = true) :
    Conserved fs ρ t ss ops := by
  rw [accepts,ite_eq_left hit,Option.any_eq_true] at ok
  obtain ⟨h,source,pass⟩ := ok
  simp only [check,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at pass
  obtain ⟨⟨x,b⟩,first,net,left,fee,right,⟨pos,labels,moves⟩,same⟩ := pass
  have size : ss.length = ops.length := by
    rw [← List.length_map (f := label fs),labels,moves]
    by_cases a : h.actor = h.owner <;> by_cases m : net = 0 <;> by_cases f : fee = 0 <;>
      simp [legs,transfers,a,m,f]
  exact ⟨h,x,b,net,fee,source,pos,left,right,AmountArithmetic.conserved left right,
    labels,moves,size,size ▸ (backed first).1,
    fun j lo hi => (backed (same j (size.symm ▸ hi) lo)).2⟩

end SoraSwap.AmountConsistency
