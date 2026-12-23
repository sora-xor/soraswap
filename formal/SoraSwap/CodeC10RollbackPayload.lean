/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentPayment

/-! The signed browser profile contains a single ContractCall and no
attachment declarations. Inspect the complete ninth field, including
its length and the terminal cursor. A malformed option or a suffix
does not establish absence. -/
namespace SoraSwap.CodeC10RollbackPayload
open CodeC10ArgumentBrowser (Seed unpack image)
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentPayment (Paid)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open NoritoChecksum (Bytes little)
open PayloadFields (decode encode readField Small)
open CallPayload (Parts parse bare fields)
open IdSyntax (Profile)

-- Native instruction custody is selected by an existential over the
-- original owner's actions. The present branch uses a supplied decoder
-- for the option payload. This proof never needs to accept that branch.
def needs {A : Type} (actions : Bytes → Option (List A)) (native : A → Bool)
    (raw : Bytes) : Option Bool := do
  let (parts,tail) := decode 9 raw
  guard (tail = [])
  match ← parts[8]? with
  | [0] => return false
  | 1::body => return (← actions body).any native
  | _ => none

structure Single (raw : Bytes) (call : CallFrame.Call) : Prop where
  executable : readField raw 3 = little 4 1 ++ CompactField.pack (CallFrame.invocation call)
  nonce : readField raw 5 = [0]
  absent : readField raw 8 = [0]
  consumed : (decode 9 raw).2 = []
  noCustody : ∀ {A : Type} (actions : Bytes → Option (List A)) (native : A → Bool),
    needs actions native raw = some false

variable {raw : Bytes} {x : Parts} {call : CallFrame.Call}

theorem complete (parsed : parse raw = some x) :
    decode 9 raw = (fields x,[]) ∧ Small (fields x) := by
  obtain ⟨fit,rfl⟩ := CallPayload.exact.mp parsed
  have small := PayloadFields.small (xs := fields x) fit.2.2.2.2.2.2.2
  exact ⟨PayloadFields.recovered small,small⟩

theorem single (ok : unpack raw = some call) : Single raw call := by
  obtain ⟨tx,parsed,found⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨all,small⟩ := complete parsed
  have executable := (CallFrame.exact.mp found).2
  have same := (CallPayload.exact.mp parsed).2
  constructor
  · rw [← same]
    exact (PayloadFields.field small (n := 3) (bs := tx.call) rfl).trans executable.symm
  · rw [← same]; exact PayloadFields.field small (n := 5) rfl
  · rw [← same]; exact PayloadFields.field small (n := 8) rfl
  · rw [all]
  · intro A actions native
    rw [needs,all]
    rfl

theorem excluded (raw : Bytes)
    (bad : readField raw 8 ≠ [0] ∨ (decode 9 raw).2 ≠ []) :
    unpack raw = none := by
  cases h : unpack raw with
  | none => rfl
  | some c =>
    have cert := single h
    exact False.elim (bad.elim (· cert.absent) (· cert.consumed))

theorem changed {fs : List Bytes} (nine : fs.length = 9) (small : Small fs)
    (tail : Bytes) (extra : fs[8]? ≠ some [0] ∨ tail ≠ []) :
    parse (encode fs ++ tail) = none := by
  cases h : parse (encode fs ++ tail) with
  | none => rfl
  | some tx =>
    have parsed := (complete h).1
    rw [← nine,PayloadFields.roundtrip small] at parsed
    obtain ⟨eq,done⟩ := Prod.mk.inj parsed
    exact False.elim (extra.elim (fun ne => ne (by rw [eq]; rfl)) (· done))

variable {n : Nat} {profile : Profile} {chain : UInt16} {e : Seed} {j : Invocation}
  {r : Run n Word} {c : MultiSigner.Call n} {a : AssetPermit.Approval n}
  {req : CanonicalRequest.Accepted} {delivery : BrowserSubmission.Delivery (r.p.context a.ticket.key)}

def Bound (e : Seed) (t : AssetIntent.Ticket) {ctx : SignedCalls.Context}
    (d : BrowserSubmission.Delivery ctx) :=
  ∃ arg,
    Single d.exchange.localPayload (CallBinding.make t (image e) arg) ∧
    Single d.exchange.draft.payload (CallBinding.make t (image e) arg) ∧
    d.exchange.localPayload = d.exchange.draft.payload

theorem bound (payment : Paid profile chain e j r c a req delivery) :
    Bound e a.ticket delivery := by
  obtain ⟨_,_,_,binding⟩ := payment.fields
  obtain ⟨arg,tx,_⟩ := binding.args
  exact ⟨arg,single tx.localCall,single tx.submitted,tx.identical⟩

end SoraSwap.CodeC10RollbackPayload
