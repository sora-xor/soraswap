/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptOperation
import SoraSwap.AttemptInterval

namespace AttemptOutcome
open SoraSwap
open Ledger (State Op)
open MultiSigner (Call Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Accepted)
open WireList (Capture capture)
open AttemptRollback (trim)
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
open WireAdmission (isolate)
open AttemptInterval (emptyRange Rejected)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs left right : List (Step p n)}
  {c : Call n} {j i k : Nat} {req : Accepted} {cap : Capture} {vs : List Capture}
  {enc : Encoding} {m : Layout n} {protect : Users} {strict : Bool} {w v : Store}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {raw : Bytes}
  {forms : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {env : Present} {client : ClientIdentity.Request}
  {op : Op n} {u : State n} {l z : Iroha.Ledger} {pre post : List Tagged}

def Processed (s : State n) (xs left : List (Step p n)) (c : Call n)
    (bs : List (Batch n)) (vs : List Capture) (m : Layout n) (w v : Store)
    (ts : List Tagged) (enc : Encoding) (protect : Users) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (raw : Bytes) (order : List (Option Channel)) :=
  ∀ i : Nat, ∀ op, c.inv.ops[i]? = some op →
    let k := (posted s left).length
    ∃ pre post l z cap j req d sig,
      Posted m s (ledger s xs) w v ts bs k i (batch c) op pre post l z ∧
      Bound enc m protect p s xs bs ps forms secrets raw order vs k i (batch c) op l cap j req ∧
      c.tag = some (j,req) ∧ Event.send j (.browser d) ∈ events left ∧
      capture d = cap ∧ WireOrigin.Sent 369 taira p j req d sig ∧
      c.inv.auth (state s bs (index bs k i)) op = true ∧
      Ledger.step c.inv.auth (state s bs (index bs k i)) op = some (state s bs (index bs k i + 1))

theorem grant (split : xs = left ++ .invoke c :: right)
    (done : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) (atOp : c.inv.ops[i]? = some op)
    (path : posted s xs = bs)
    (kPos : k = (posted s left).length) :
    c.inv.auth (state s bs (index bs k i)) op = true ∧
    Ledger.step c.inv.auth (state s bs (index bs k i)) op = some (state s bs (index bs k i + 1)) := by
  have full := PostedHistory.occurrence split done active
  rw [path] at full
  have before : (bs.flatMap Batch.ops).take (index bs k i) =
      (posted s left).flatMap Batch.ops ++ c.inv.ops.take i := by
    have inside := (List.getElem?_eq_some_iff.mp atOp).choose
    rw [full,kPos,index,List.take_left,List.flatMap_append,List.flatMap_cons,List.take_add,
      List.take_left,List.drop_left,show (batch c).ops = c.inv.ops from rfl,
      List.take_append_of_le_length (Nat.le_of_lt inside)]
  have slot : bs[k]? = some (batch c) := by
    rw [full,kPos,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  obtain ⟨u,y,pre,one,_⟩ := isolate done atOp
  have start : NativeScope.replayLedger s ((bs.flatMap Batch.ops).take (index bs k i)) = some u := by
    rw [before,NativeScope.sequential]
    exact ⟨_,WireAdmission.postedReplay s left,NativeScope.replayed pre⟩
  have finish : NativeScope.replayLedger s ((bs.flatMap Batch.ops).take (index bs k i+1)) = some y := by
    obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp (WireLocation.forward slot (i := i) (op := op) atOp)
    rw [List.take_succ_eq_append_getElem bound,hit,NativeScope.sequential]
    exact ⟨u,start,NativeScope.replayed (auth := c.inv.auth)
      (Option.bind_eq_some_iff.mpr ⟨y,one,rfl⟩)⟩
  rw [(FundingJournal.executed start).closed,(FundingJournal.executed finish).closed] at one
  exact ⟨(Ledger.exact_step one).1,one⟩

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369 m
    protect strict taira.bytes p s w v (trim s xs) ts bs ps rows)
    (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)

include history ok in
theorem postedCall (split : xs = left ++ .invoke c :: right)
    (done : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) :
    Processed s xs left c bs vs m w v ts enc protect ps forms secrets raw order := by
  intro i op atOp
  have path := AttemptGate.orderEq history
  have slot : bs[(posted s left).length]? = some (batch c) := by
    rw [← path,PostedHistory.occurrence split done active,List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    rfl
  obtain ⟨pre,post,l,z,cap,j,req,record,paid,_⟩ :=
    AttemptOperation.atOperation history ok slot (i := i) (op := op) atOp
  obtain ⟨d,sig,seen,exactCap,signed⟩ :=
    AttemptOperation.sent (AttemptGate.accepted.mp ok).2.1 split done active rfl paid
  have tag : c.tag = some (j,req) := by
    have fixed := paid.signer.paid.tag
    obtain ⟨⟨who,r⟩,hit,eq⟩ := Option.map_eq_some_iff.mp fixed
    obtain ⟨rfl,same⟩ := Prod.mk.inj eq
    cases Subtype.ext same
    exact hit
  exact ⟨pre,post,l,z,cap,j,req,d,sig,record,paid,tag,seen,exactCap,signed,
    grant split done active atOp path rfl⟩

include history ok in
theorem classify (split : xs = left ++ .invoke c :: right) :
    (c.inv.ops = [] ∧ emptyRange s left [.invoke c]) ∨
    (∃ i op u, Rejected s left c i op u ∧
      release env client enc protect s (left ++ right) forms secrets idle texts ps rows order vs = some raw) ∨
    (∃ t, Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t ∧ c.inv.ops ≠ [] ∧
      posted s (left ++ [.invoke c]) = posted s left ++ [batch c] ∧
      (posted s (left ++ [.invoke c])).flatMap Batch.ops = (posted s left).flatMap Batch.ops ++ c.inv.ops ∧
      Processed s xs left c bs vs m w v ts enc protect ps forms secrets raw order) := by
  by_cases no : c.inv.ops = []
  · exact .inl ⟨no,(AttemptInterval.silent (.inr no)).1⟩
  cases ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops with
  | none =>
    obtain ⟨i,op,u,bad⟩ := AttemptInterval.rejected.mp ran
    rw [split,AttemptGate.congruent (bad.unchanged right)] at ok
    exact .inr (.inl ⟨i,op,u,bad,ok⟩)
  | some t =>
    obtain ⟨post,effects,_⟩ := AttemptInterval.committed ran no
    exact .inr (.inr ⟨t,rfl,no,post,effects,postedCall history ok split ran no⟩)

open Lean in
run_elab do
  for name in #[`AttemptOutcome.grant,
      `AttemptOutcome.postedCall,
      `AttemptOutcome.classify] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptOutcome
