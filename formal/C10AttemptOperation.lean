/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptSigner

namespace AttemptOperation
open SoraSwap
open Ledger (State Op)
open MultiSigner (Call Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Accepted)
open WireList (Capture capture)
open AttemptRollback (trim preserved)
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
open ClientIdentity (Present)
open AttemptGate (release)
open WireCertificate (Bound)
open WireOperations (Posted state)
open WireLocation (index)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs left right : List (Step p n)}
  {b : Batch n} {c : Call n} {j i k : Nat} {req : Accepted} {cap : Capture}
  {vs : List Capture} {enc : Encoding} {m : Layout n} {protect : Users} {strict : Bool}
  {w v : Store} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {raw : Bytes} {forms : Codecs} {secrets : Credentials} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)} {env : Present}
  {client : ClientIdentity.Request} {op : Op n} {l z : Iroha.Ledger} {pre post : List Tagged}
  {e : Iroha.LedgerEvent}

/-- A single call can post multiple operations. The exact observed
signature and payload precede this very call and the actual grant is
checked after every preceding operation of the call. -/
def Witness (s : State n) (xs : List (Step p n)) (bs : List (Batch n)) (k i : Nat)
    (b : Batch n) (op : Op n) (cap : Capture) (j : Nat) (req : Accepted) :=
  ∃ front, ∃ call : Call n, ∃ rest last d sig,
    xs = front ++ .invoke call :: rest ∧ b = batch call ∧ call.tag = some (j,req) ∧
    k = (posted s front).length ∧
    Event.send j (.browser d) ∈ events front ∧ capture d = cap ∧
    WireOrigin.Sent 369 taira p j req d sig ∧
    Ledger.run call.inv.auth (ledger s front) call.inv.ops = some last ∧
    Ledger.run call.inv.auth (ledger s front) (b.ops.take i) = some (state s bs (index bs k i)) ∧
    call.inv.auth (state s bs (index bs k i)) op = true ∧
    Ledger.step call.inv.auth (state s bs (index bs k i)) op = some (state s bs (index bs k i + 1)) ∧
    Ledger.run call.inv.auth (state s bs (index bs k i + 1)) (b.ops.drop (i+1)) = some last

theorem sent (checked : EarlierSend.check s xs vs = true)
    (split : xs = left ++ .invoke c :: right)
    (done : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) (position : k = (posted s left).length)
    (signed : Bound enc m protect p s xs bs ps forms secrets raw order vs k i (batch c) op l cap j req) :
    ∃ d sig, Event.send j (.browser d) ∈ events left ∧ capture d = cap ∧
      WireOrigin.Sent 369 taira p j req d sig := by
  have slot := signed.receipt
  rw [position] at slot
  obtain ⟨d,earlier,request,eq⟩ :=
    EarlierSend.atCall checked split done active signed.signer.paid.tag slot
  obtain ⟨sig,wire⟩ :=
    AttemptSigner.verifyDelivery signed.signer.profile signed.matched request eq
  exact ⟨d,sig,earlier,eq,wire⟩

theorem witnessed (checked : EarlierSend.check s xs vs = true)
    (atOp : b.ops[i]? = some op)
    (signed : Bound enc m protect p s xs bs ps forms secrets raw order vs k i b op l cap j req) :
    Witness s xs bs k i b op cap j req := by
  obtain ⟨front,call,rest,last,loc,rfl,tag,position,ran,pre,grant,applied,tail⟩ := signed.admitted
  have active : call.inv.ops ≠ [] := by
    intro empty
    simp [batch,empty] at atOp
  obtain ⟨d,sig,early,eq,wire⟩ := sent checked loc ran active position signed
  exact ⟨front,call,rest,last,d,sig,loc,rfl,tag,position,early,eq,wire,ran,pre,grant,applied,tail⟩

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369 m
    protect strict taira.bytes p s w v (trim s xs) ts bs ps rows)
    (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)

include history ok in
theorem atOperation (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    ∃ pre post l z cap j req,
      Posted m s (ledger s xs) w v ts bs k i b op pre post l z ∧
      Bound enc m protect p s xs bs ps forms secrets raw order vs k i b op l cap j req ∧
      Witness s xs bs k i b op cap j req := by
  obtain ⟨pre,post,l,z,cap,j,req,record,paid⟩ :=
    WireCertificate.atOperation history (AttemptGate.core history ok) slot atOp
  have signed := AttemptSigner.bound history ok paid slot atOp
  rw [← (preserved s xs).balances] at record
  exact ⟨pre,post,l,z,cap,j,req,record,signed,witnessed (AttemptGate.accepted.mp ok).2.1 atOp signed⟩

include history ok in
theorem atEvent (split : ts = pre ++ (true,e) :: post) :
    ∃ k i b op l z cap j req, m.event op = e ∧
      Posted m s (ledger s xs) w v ts bs k i b op pre post l z ∧
      Bound enc m protect p s xs bs ps forms secrets raw order vs k i b op l cap j req ∧
      Witness s xs bs k i b op cap j req := by
  obtain ⟨k,i,b,op,l,z,cap,j,r,eq,record,paid⟩ :=
    WireCertificate.atEvent history (AttemptGate.core history ok) split
  have signed := AttemptSigner.bound history ok paid record.batch record.operation
  rw [← (preserved s xs).balances] at record
  exact ⟨k,i,b,op,l,z,cap,j,r,eq,record,signed,
    witnessed (AttemptGate.accepted.mp ok).2.1 record.operation signed⟩

open Lean in
run_elab do
  for name in #[`AttemptOperation.sent,
      `AttemptOperation.witnessed,
      `AttemptOperation.atOperation,
      `AttemptOperation.atEvent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptOperation
