/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverResponse

namespace CoverPayment
open SoraSwap
open GuestCover (guest payment observation)
open CodeC10GuestDisclosure (contents)
open CodeC10IntervalOutput (Protected)
open IdentifierSamples (profile)
open NativeC10ReceiptOutput (Plan render)
open NativeC10Privacy (View Slice)
open ClientEcho (Credentials utf8)
open SigningFiles (Bytes)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

open GuestPrincipal (quantity)
open CodeC10ArgumentOutput (patterns representations Guarded)
open CodeC10IntervalOutput (Hidden)
set_option exponentiation.threshold 512

def auditPlan : Plan 2 :=
  ⟨⟨⟨fun _ => none,fun q => some (utf8 (toString q))⟩,fun _ => none,
      fun err => if err.isSome then none else some (utf8 "OK")⟩,
    [⟨.host (.price 0),2,1⟩],[⟨.status,1,1⟩],
    [(true,utf8 "0" ++ zeros.take 3),(true,zeros.drop 3 ++ utf8 "K")],
    modelCodecs,localCredentials,[],[],["amount"]⟩

def outputReceipt : List (CodeC10HostQueue.Input 2) × NativeC10PriceReceipt.Priced :=
  ([host observation],((pair,[]),[charge]))

theorem amountForms :
    patterns profile chain modelCodecs [("amount",.quantity quantity)] ["amount"] =
      some (representations modelCodecs (.quantity quantity) CodeC10PrincipalChecks.amount) := by decide +kernel

theorem amountHidden : Hidden (representations modelCodecs (.quantity quantity) CodeC10PrincipalChecks.amount) shown := by
  rw [← CodeC10IntervalOutput.hidden]
  decide +kernel

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2} {tr : View 2}

theorem installed (ok : Ledger.run allow s [payment.op] = some t) :
    Guarded profile chain guest (run s allow) ticket := by
  have one : PostedHistory.posted s (steps allow) = [PostedHistory.batch (invoke allow)] := by
    rw [history,ok]; rfl
  exact CodeC10ArgumentOutput.guarded (a := approval) (req := accepted) one rfl
    (approvedPayment inventory rfl ok observation) (.inl ⟨_,List.mem_cons_self⟩)

theorem restoredFields (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10IntervalOutput.signed (run s allow) = some (ticket,[("amount",.quantity quantity)]) := by
  obtain ⟨vs,read,decoded,_⟩ := installed ok
  cases Option.some.inj (decoded.symm.trans typed)
  exact CodeC10IntervalOutput.restored read typed

theorem releaseBytes (ok : Ledger.run allow s [payment.op] = some t) :
    CodeC10IntervalOutput.release profile chain guest (run s allow) [] 1 modelCodecs
      localCredentials [] [] ["amount"] (utf8 "0") (utf8 "K") = some shown := by
  obtain ⟨w,done,eq⟩ := Option.map_eq_some_iff.mp rootBytes
  refine CodeC10IntervalOutput.accepted.mpr
    ⟨_,_,_,[],w,restoredFields ok,amountForms,rfl,done,by rw [eq]; rfl,?_,?_⟩
  · exact checkedBytes
  · rw [List.flatMap_nil,List.append_nil]
    exact amountHidden

theorem protectedResponse (ok : Ledger.run allow s [payment.op] = some t) :
    Protected profile chain guest (run s allow) [] ticket modelCodecs localCredentials
      [] [] ["amount"] (utf8 "0") (utf8 "K") shown :=
  CodeC10IntervalOutput.protectedOutput (installed ok) (releaseBytes ok)

theorem exactOutput {log : List Iroha.LedgerEvent}
    (ok : Ledger.run allow s [payment.op] = some t)
    (prices : tr.host.gas = [180]) (result : tr.outcome = some ⟨none,log⟩) :
    render profile chain 1 (trace s allow inventory) tr auditPlan outputReceipt = some shown := by
  refine NativeC10ReceiptOutput.rendered.mpr
    ⟨utf8 "0",utf8 "K",?_,?_,releaseBytes ok,?_,rfl⟩
  · simp only [auditPlan,NativeC10Privacy.select,List.mapM_cons,List.mapM_nil,
      NativeC10Privacy.take,NativeC10Privacy.source,CodeC10HostCapture.source,prices]
    rfl
  · simp only [auditPlan,NativeC10Privacy.select,List.mapM_cons,List.mapM_nil,
      NativeC10Privacy.take,NativeC10Privacy.source,result]
    rfl
  · simp [auditPlan]

theorem withheld {front back : Bytes} {plan : Plan 2}
    (ok : Ledger.run allow s [payment.op] = some t)
    (marked : "amount" ∈ plan.keys)
    (leak : List.IsInfix (utf8 "0.25") front ∨ List.IsInfix (utf8 "0.25") back) :
    CodeC10IntervalOutput.release profile chain guest (run s allow) [] 1 plan.forms
      plan.credentials plan.idle plan.texts plan.keys front back = none := by
  cases test : CodeC10IntervalOutput.release profile chain guest (run s allow) [] 1 plan.forms
      plan.credentials plan.idle plan.texts plan.keys front back with
  | none => rfl
  | some raw =>
    have proof := installed ok
    have old := (CodeC10IntervalOutput.previous proof test).1
    have absent := (CodeC10ArgumentOutput.text proof marked old
      (value := "0.25") (form := "0.25") rfl (by decide) (.inl rfl)
      (bs := raw) (by simp)).1
    obtain ⟨w,_,eq⟩ := (CodeC10IntervalOutput.protectedOutput proof test).exact
    rw [eq,List.infix_append_iff] at absent
    exact False.elim (absent (leak.imp_right fun h =>
      Or.inl (List.infix_append_iff.mpr (.inr (.inl h)))))

theorem changedRead {log : List Iroha.LedgerEvent}
    (ok : Ledger.run allow s [payment.op] = some t)
    (prices : tr.host.gas = [180]) (result : tr.outcome = some ⟨none,log⟩) :
    render profile chain 1 (trace s allow inventory) tr
      {auditPlan with reads := [(true,utf8 "1" ++ zeros ++ utf8 "K")]} outputReceipt = none := by
  obtain ⟨l,r,first,last,exactBytes,_⟩ := NativeC10ReceiptOutput.rendered.mp
    (exactOutput ok prices result)
  let alternative : Plan 2 :=
    {auditPlan with reads := [(true,utf8 "1" ++ zeros ++ utf8 "K")]}
  change render _ _ _ _ _ alternative _ = none
  cases test : render profile chain 1 (trace s allow inventory) tr alternative outputReceipt with
  | none => rfl
  | some raw =>
    obtain ⟨x,y,one,two,pass,_,same⟩ := NativeC10ReceiptOutput.rendered.mp test
    cases Option.some.inj (one.symm.trans first)
    cases Option.some.inj (two.symm.trans last)
    have eq : raw = shown := Option.some.inj (pass.symm.trans exactBytes)
    exact False.elim ((by decide : CodeC10Slices.captured alternative.reads ≠ shown) (same.trans eq))

open GuestChildren (env)
open GuestCover (seed)
open CodeC10PriceSchedule (production)
variable {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}

theorem gateView (ok : Ledger.run allow s [payment.op] = some t)
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change q.queued)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names literals guest output.principals
      (run s allow) [host observation] tr = true) :
    tr.host.rows = [stamped] ∧ tr.host.gas = [180] ∧
    ∃ log, tr.outcome = some ⟨none,log⟩ := by
  simp only [NativeC10JournalReceipt.check,NativeC10Package.verify,NativeC10Payment.verify,
    NativeC10Registered.verify,NativeC10Invocation.verify,NativeC10Deployment.verify,
    Bool.and_eq_true] at gate
  have seen := gate.2.2.1.1.2.1.1.2.1.1
  obtain ⟨_,actual,policy⟩ :=
    (NativeC10Verification.verified imageCoverage (checked ok) rfl hostPrepared valid).mp seen
  have success : ∃ log, tr.outcome = some ⟨none,log⟩ := by
    unfold NativeC10Protection.check at policy
    split at policy
    · exact ⟨_,by assumption⟩
    · exact False.elim (Bool.false_ne_true policy)
  simp only [NativeC10Privacy.observe,CodeC10HostCapture.actual,Option.map_eq_some_iff] at actual
  obtain ⟨_,⟨⟨next,gs⟩,ran,rfl⟩,rfl⟩ := actual
  obtain ⟨items,_,_,_,price,_⟩ := retained valid ran
  refine ⟨?_,price,success⟩
  change CodeC10HostLimits.suffix q next = [stamped]
  rw [CodeC10HostLimits.suffix,items,List.drop_left]

theorem publishedResponse (ok : Ledger.run allow s [payment.op] = some t)
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change q.queued) (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names literals guest output.principals
      (run s allow) [host observation] tr = true) :
    NativeC10ReceiptOutput.publish profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan = some shown := by
  obtain ⟨rows,prices,log,success⟩ := gateView ok valid gate
  have tags : [stamped.origin] = tr.host.rows.map CodeC10HostQueue.Effect.origin := by
    rw [rows]; rfl
  exact NativeC10ReceiptOutput.accepted.mpr
    ⟨_,_,(fromRetained ok).mpr ⟨⟨tags,caller⟩,gate⟩,exactOutput ok prices success⟩

theorem refusedResponse (bad : Ledger.run allow s [payment.op] = none) :
    NativeC10ReceiptOutput.publish profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr auditPlan = none := by
  apply NativeC10ReceiptOutput.refused
  cases h : NativeC10HostReceipt.fromRows profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace s allow inventory) [observation] tr with
  | none => rfl
  | some pair =>
    rcases pair with ⟨xs,a⟩
    have pass := (NativeC10HostReceipt.rows.mp h).2
    simp only [NativeC10HostReceipt.verify,bind,Option.bind_eq_some_iff] at pass
    obtain ⟨_,started,_⟩ := pass
    exact False.elim (by cases (declined bad).1.symm.trans started)

open Lean in
run_elab do
  for name in #[`CoverPayment.rootBytes, `CoverPayment.checkedBytes, `CoverPayment.exactOutput,
      `CoverPayment.withheld, `CoverPayment.changedRead, `CoverPayment.protectedResponse,
      `CoverPayment.gateView, `CoverPayment.publishedResponse, `CoverPayment.refusedResponse] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
