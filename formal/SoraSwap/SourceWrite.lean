/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterAmounts

/-!
Construct one principal instruction from its source binding. These
functions receive no approval, target instruction or transfer amount.
The three families requiring a whole quote are handled in SourceBatch.
-/
namespace SoraSwap.SourceWrite
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetOperands (Operand fields)
open AssetBinding (Binding)
open Ledger (Op)
open AssetSignatures (all)
open WriterAmounts (Model Review)
open PostedHistory (Policy)

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {i : Nat} {b : Binding} {op : Op n}
  {a : AssetPermit.Approval n} {d : Policy n} {m : Model n} {ops : List (Op n)}
  {k : Nat} {req : CanonicalRequest.Request} {vs : AssetValues.Values}
  {site : AssetPath.Site} {line : AssetInstruction.Instruction n}

def principal (ρ : Resolution n) (t : Ticket) (i : Nat) (b : Binding) (key : String) :=
  (AssetPrincipal.select t.signature b key).bind (AssetPrincipal.read ρ t i)

def account (ρ : Resolution n) (t : Ticket) (i : Nat) (b : Binding) (key : String) : Option (Fin n) :=
  match principal ρ t i b key with
  | some (.account w) => some w
  | _ => none

def quantity (ρ : Resolution n) (t : Ticket) (i : Nat) (b : Binding) (coin : Ledger.Asset) :
    Option Nat :=
  match AssetOperands.reference t.signature b "amount" with
  | some key => (t.args.lookup key).bind AssetNumber.quantity
  | none =>
    match AmountRead.select b with
    | some (f,r) => AmountRead.evaluate ρ t f r i
    | none =>
      match AmountFormula.select b with
      | some (f,r) => AmountFormula.evaluate ρ t f r i coin
      | none =>
        match AmountLocal.select b with
        | some (f,r) => AmountLocal.evaluate ρ t f r i coin
        | none => none

def emit (ρ : Resolution n) (t : Ticket) (i : Nat) (b : Binding) : Option (Op n) := do
  let some (.asset coin) := principal ρ t i b "asset_definition" | none
  let who := account ρ t i b
  let cost := quantity ρ t i b coin
  match b.write.kind with
  | .register => return ⟨coin,.registerOnce⟩
  | .transfer => return ⟨coin,.transfer (← who "source") (← who "destination") (← cost)⟩
  | .mint => return ⟨coin,.mint (← who "account") (← cost)⟩
  | .burn => return ⟨coin,.burn (← who "account") (← cost)⟩

theorem resolves (provenance : AssetPrincipal.Bound ρ t b i op)
    {key : String} {v : Operand n} (field : (key,v) ∈ fields op)
    (typed : v.kind ≠ .quantity) : principal ρ t i b key = some v := by
  obtain ⟨src,sel,_,value⟩ := provenance key v field typed
  rw [principal,sel]
  exact value

def Ordinary (t : Ticket) :=
  t.signature.root ≠ AmountRoute.root ∧ SwapIntent.route t.signature.root = none ∧
    N3xIntent.route t.signature.root = none

theorem exactAmount (review : Review d m)
    (checked : ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
      d.approvals k req a vs ops)
    (atLine : ApprovalSites.Line m.functions m.word d.resolve (d.users k).account a vs
      i line site b op)
    (ordinary : Ordinary a.ticket)
    (field : ("amount",Operand.quantity (LedgerScale.amount op.action)) ∈ fields op) :
    quantity d.resolve a.ticket i b op.asset = some (LedgerScale.amount op.action) := by
  have matched := atLine.source.matched
  rw [quantity]
  cases ref : AssetOperands.reference a.ticket.signature b "amount" with
  | some key =>
    obtain ⟨_,text,hit,parse,_⟩ := matched.parameters _ _ field key (AssetOperands.reference_iff.mp ref)
    simp only [hit,Option.bind_some]
    exact parse
  | none =>
    have slot : ("amount",AssetABI.Kind.quantity) ∈ AssetOperands.slots b.write.kind := by
      rw [matched.kind,← AssetOperands.schema]
      exact List.mem_map_of_mem field
    have product := ((AmountCoverage.source_spec a.ticket.signature b).2 "amount" slot).2.2.2.mpr
      ⟨by
        rintro ⟨key,link⟩
        rw [AssetOperands.reference_iff.mpr link] at ref
        contradiction,ordinary.2⟩
    have evidence := AmountBindingCoverage.enforced review.abi review.inventory checked atLine product
    cases read : AmountRead.select b with
    | some r => exact (atLine.amount.mapped _ _ read).2
    | none =>
      cases form : AmountFormula.select b with
      | some r => exact atLine.amount.formula _ _ form
      | none =>
        cases localRule : AmountLocal.select b with
        | some r => exact atLine.amount.product _ _ localRule
        | none =>
          rcases evidence with ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,_,eq,_⟩ | ⟨_,tick,_⟩
          · rw [read] at eq; contradiction
          · rw [form] at eq; contradiction
          · rw [localRule] at eq; contradiction
          exact False.elim (ordinary.1 tick)

theorem assemble (bound : AssetPrincipal.Bound ρ t b i op)
    (kind : b.write.kind = AssetTrace.kind op.action)
    (cost : ("amount",Operand.quantity (LedgerScale.amount op.action)) ∈ fields op →
      quantity ρ t i b op.asset = some (LedgerScale.amount op.action)) :
    emit ρ t i b = some op := by
  have asset := resolves bound (key := "asset_definition") (v := .asset op.asset)
    List.mem_cons_self (by simp [Operand.kind])
  have who (key : String) (w : Fin n) (hit : (key,Operand.account w) ∈ fields op) :
      account ρ t i b key = some w := by
    rw [account,resolves bound hit (by simp [Operand.kind])]
  obtain ⟨coin,act⟩ := op
  cases act with
  | registerOnce => simp only [emit,asset,kind,AssetTrace.kind]; rfl
  | transfer src dst q =>
    have first := who "source" src (by simp [fields])
    have second := who "destination" dst (by simp [fields])
    simp only [emit,asset,kind,AssetTrace.kind,first,second,cost (by simp [fields,LedgerScale.amount])]
    rfl
  | mint w q | burn w q =>
    have actor := who "account" w (by simp [fields])
    simp only [emit,asset,kind,AssetTrace.kind,actor,cost (by simp [fields,LedgerScale.amount])]
    rfl

theorem reconstruct (review : Review d m)
    (checked : ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
      d.approvals k req a vs ops)
    (atLine : ApprovalSites.Line m.functions m.word d.resolve (d.users k).account a vs
      i line site b op)
    (ordinary : Ordinary a.ticket) :
    emit d.resolve a.ticket i b = some op := by
  exact assemble atLine.principals atLine.source.matched.kind (exactAmount review checked atLine ordinary)

end SoraSwap.SourceWrite
