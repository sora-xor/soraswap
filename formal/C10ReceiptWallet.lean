/- SPDX-License-Identifier: Apache-2.0 -/
import C10EmissionWallet
import SoraSwap.ReceiptSource

/-! Relate wallet releases to the original native input and output.
Duplicate transaction payloads fail before the service consumes a nonce.
The authenticated log is required for historical attribution only. -/
namespace ReceiptWallet
open SoraSwap
open ReceiptSource (Backend Batch Log Match Selected authority channel)
open EmissionInput (Projection Checked document)
open ExportServer (Service serve)
open ExportGate (Envelope)
open ExportProof (Observation)
open SignerTimeline (Population)
open KeyedWorld (World)
open StatementCommit (Store)
open StatementAuthority (Attempt)
open EventPrivacy (Amounts)
open ExportReader (decision)
open StateRoot (Bytes)

variable {pop : Population} {n : Nat}

structure Evidence (a : Service pop n) (e : Envelope) (backend : Backend) (seen : Observation)
    (w v : NativeProgram.Store) (first last : World) where
  log : Log backend seen a.policy.key e
  witnesses : ∀ m p, log.issued e m p → ExportProof.Safe (document p) a.pages first last
  runs : GrantSeries.Tracked a.env pop a.data.s w v a.data.xs a.jobs
  mapped : AssetTrace.Mapped bundle (MultiSigner.invocations a.data.xs)
  backed : Ledger.Backed a.data.s

variable {a : Service pop n} {e : Envelope} {backend : Backend} {seen : Observation}
  {w v : NativeProgram.Store} {first last : World} {s : Store} {request : Attempt}
  {q : Amounts} {p : Projection} {m : Batch}

def trust (h : Evidence a e backend seen w v first last) :
    EmissionReader.Evidence a e (authority backend) seen w v first last where
  channel := channel h.log
  witnesses x issued := by
    obtain ⟨batch,hit⟩ := issued
    exact h.witnesses batch x hit
  runs := h.runs
  mapped := h.mapped
  backed := h.backed

theorem repeated {r : ExportRecord.Record} (wire : ExportRecord.write r = e.wire)
    {i j : Nat} {x y : KeyedCoverage.Row} (left : r.transactions.rows[i]? = some x)
    (right : r.transactions.rows[j]? = some y)
    (same : x.transaction.payload = y.transaction.payload) (different : i ≠ j) :
    serve a e s request = (s,none) :=
  ExportServer.rejected (ExportGate.repeated wire left right same different)

theorem observe (h : Evidence a e backend seen w v first last) :
    (serve a e s request).2 = (decision a e s request).map (PurposePrivacy.total a.data) :=
  EmissionReader.observed (trust h)

theorem coverage (h : Evidence a e backend seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ batch x, h.log.issued e batch x ∧ backend.certified batch.block ∧
      Selected backend.verifier batch x ∧ batch.block.cut = a.policy.expected ∧
      ExportRecord.write (document x) = e.wire ∧
      ∀ i : Nat, (i < batch.block.inputs ∨ i < batch.block.outputs) ↔
        ∃ row tx original, x.checked[i]? = some row ∧
          Match backend.verifier batch x i row tx original := by
  obtain ⟨x,_,issued,ran,_,ready,_⟩ := EmissionReader.release (trust h) ok
  obtain ⟨batch,hit⟩ := issued
  have source := h.log.source e batch x hit
  have sel := ReceiptSource.exact.mp source.checked
  exact ⟨batch,x,hit,source.certified,sel,sel.same.trans ready.accepted.selected,
    EmissionSource.encoded ran,fun _ => ReceiptSource.atPosition sel⟩

theorem debits (h : Evidence a e backend seen w v first last)
    (ok : (serve a e s request).2 = some q) :
    ∃ batch x ticket, h.log.issued e batch x ∧ backend.certified batch.block ∧
      batch.block.cut = a.policy.expected ∧ decision a e s request = some ticket ∧
      q = PurposePrivacy.total a.data ticket ∧
      ∀ (i : Nat) (row : Checked) (j : Nat) (raw : QuantityFact.Fact Bytes),
        x.checked[i]? = some row → row.call.effects[j]? = some raw →
        GrantWallet.debit raw = some (a.data.r.keys.wallet ticket.asset ticket.wallet) →
        (∃ tx original, Match backend.verifier batch x i row tx original) ∧
        EmissionWallet.Charged a (authority backend) x ticket i j row raw := by
  obtain ⟨batch,x,hit,certified,selected,pin,_,_⟩ := coverage h ok
  obtain ⟨ticket,choice,amount,charged⟩ :=
    EmissionWallet.debits (trust h) ok (p := x) ⟨batch,hit⟩
  refine ⟨batch,x,ticket,hit,certified,pin,choice,amount,?_⟩
  intro i row j raw pos atEffect debit
  exact ⟨ReceiptSource.atCall selected pos,charged i row j raw pos atEffect debit⟩

end ReceiptWallet

open Lean in
run_elab do
  for name in #[
      `ReceiptWallet.repeated,
      `ReceiptWallet.observe,
      `ReceiptWallet.coverage,
      `ReceiptWallet.debits] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
