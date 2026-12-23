/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalPrivacy
import SoraSwap.WriterExample
import NativeC10FailureOutput

/-! A host attempt that reaches a rejecting native handler. The journal
describes attempted work. The modeled commit restores the opening store,
including for any substitution of the unexecuted suffix. -/
namespace SoraSwap.C10PrincipalRollback
open NativeC10ReceiptOutput (Plan)
open NativeC10PrincipalOutput (Audit)
open NativeC10ChildReceipt (Transcript)
open NativeC10Privacy (View Slice observe select)
open NativeC10Routing (Domains dispatch actor)
open NativeScale (Layout)
open NativeProgram (Store Call run commit perform)
open NativeC10Handlers (calls)
open CodeC10HostQueue (State Effect Input Pricing project change)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (ops Checked Literals)
open CodeC10Slices (captured)
open MultiSigner (events journal Row)
open WriterCustody (Audited Sessions)
open SigningFiles (Bytes)
open C10PrincipalPrivacy (Policy selection channels native)
set_option Elab.async false

variable {n : Nat} {m : Layout n} {d : Domains} {w : Store} {t : Transcript n}
    {xs : List (Input n)} {s : State n} {query : Option Catalog} {fees : Pricing n}
    {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
    {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
    {policy : Policy t} {plan : Plan n} {audit : Audit} {order : List Slice}
    {raw : Bytes} {sessions : Sessions t.p} {tr : View n}

def screen (policy : Policy t) (plan : Plan n) (order : List Slice) (audit : Audit)
    (receipt : Option (View n)) : Option Bytes := do
  let tr ← receipt
  let raw ← NativeC10FailureOutput.release plan.forms plan.credentials (events t.xs) plan.idle
    plan.texts plan.codec receipt order audit.reads
  let encoded ← native plan tr
  let sel := selection policy plan
  if SharedCheck.accepted t.s t.xs && PrincipalPrivacy.accept sel policy.inputs (events t.xs) &&
    FragmentSecrets.check sel (events t.xs) (channels policy tr audit raw encoded)
      policy.budget policy.width then some raw else none

theorem accepted {receipt : Option (View n)} :
    screen policy plan order audit receipt = some raw ↔
      NativeC10FailureOutput.release plan.forms plan.credentials (events t.xs) plan.idle
        plan.texts plan.codec receipt order audit.reads = some raw ∧
      ∃ tr encoded, receipt = some tr ∧ native plan tr = some encoded ∧
        SharedCheck.accepted t.s t.xs = true ∧
        PrincipalPrivacy.accept (selection policy plan) policy.inputs (events t.xs) = true ∧
        FragmentSecrets.Safe (selection policy plan) (events t.xs)
          (channels policy tr audit raw encoded) policy.budget policy.width := by
  constructor
  · intro h
    simp only [screen,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,seen,out,release,bs,encoded,ok⟩ := h
    split at ok
    · rename_i pass
      cases Option.some.inj ok
      obtain ⟨joint,safe⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨clear,valid⟩ := Bool.and_eq_true_iff.mp joint
      exact ⟨release,v,bs,seen,encoded,clear,valid,FragmentSecrets.check_iff.mp safe⟩
    · contradiction
  · rintro ⟨ok,v,bs,seen,encoded,clear,valid,safe⟩
    subst receipt
    simp [screen,ok,encoded,clear,valid,FragmentSecrets.check_iff.mpr safe]

theorem noEvent {index offset count : Nat} {receipt : Option (View n)}
    (hit : (⟨.event index,offset,count⟩ : Slice) ∈ order) :
    screen policy plan order audit receipt = none := by
  cases h : screen policy plan order audit receipt with
  | none => rfl
  | some out =>
    have ok := (accepted.mp h).1
    rw [NativeC10FailureOutput.noEvent hit] at ok
    contradiction

theorem size {α β : Type} {f : α → Option β} {us : List α} {vs : List β}
    (sent : us.mapM f = some vs) : us.length = vs.length := by
  induction us generalizing vs with
  | nil => cases Option.some.inj sent; rfl
  | cons x us ih =>
    rw [List.mapM_cons] at sent
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp sent
    obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    simp [ih tail]

def Failure (m : Layout n) (d : Domains) (w : Store) (tr : View n)
    (cs : List Call) (err : Iroha.Err) (j : Nat) (e : Effect n) :=
  ∃ left right pre bad post mid,
    tr.host.rows = left ++ e :: right ∧ left.length = j ∧
    cs = pre ++ bad :: post ∧ pre.length = j ∧ calls m d left = some pre ∧
    dispatch m d e = some bad ∧ bad.actor = actor e ∧
    run w pre = .ok mid ∧ perform mid bad = .error err ∧
    ∀ tail, commit w (pre ++ bad :: tail) = (⟨some err,[]⟩,w)

theorem Failure.prefixes {cs : List Call} {err : Iroha.Err} {j : Nat} {e : Effect n}
    (failure : Failure m d w tr cs err j e) (i : Nat) :
    ((∃ v, run w (cs.take i) = .ok v) ↔ i ≤ j) ∧
      (j < i → run w (cs.take i) = .error err) := by
  obtain ⟨_,_,pre,bad,post,mid,_,_,eq,pos,_,_,_,first,fail,_⟩ := failure
  have later : j < i → run w (cs.take i) = .error err := by
    intro lt
    have cut : i - pre.length = i - (j + 1) + 1 := by omega
    rw [eq,List.take_append,List.take_of_length_le (by omega : pre.length ≤ i),
      cut,List.take_succ_cons,NativeProgram.run_append,first]
    simp [run,fail]
  refine ⟨⟨?_,?_⟩,later⟩
  · rintro ⟨v,ok⟩
    apply Nat.le_of_not_gt
    intro lo
    rw [later lo] at ok
    contradiction
  · intro le
    rw [eq,List.take_append_of_le_length (by omega : i ≤ pre.length)]
    have split : run w (pre.take i ++ pre.drop i) = .ok mid := by
      rw [List.take_append_drop,first]
    rw [NativeProgram.run_append] at split
    cases h : run w (pre.take i) with
    | ok v => exact ⟨v,rfl⟩
    | error err => rw [h] at split; contradiction

theorem Failure.unique {cs : List Call} {err err' : Iroha.Err} {j k : Nat} {e f : Effect n}
    (x : Failure m d w tr cs err j e) (y : Failure m d w tr cs err' k f) :
    j = k ∧ e = f ∧ err = err' := by
  have left := (x.prefixes j).1.mpr (Nat.le_refl _)
  have right := (y.prefixes k).1.mpr (Nat.le_refl _)
  have eq := Nat.le_antisymm ((y.prefixes j).1.mp left) ((x.prefixes k).1.mp right)
  subst k
  have same := ((x.prefixes (j+1)).2 (Nat.lt_succ_self _)).symm.trans
    ((y.prefixes (j+1)).2 (Nat.lt_succ_self _))
  obtain ⟨_,_,_,_,_,_,cut,first,_⟩ := x
  obtain ⟨_,_,_,_,_,_,atOther,second,_⟩ := y
  exact ⟨rfl,Option.some.inj ((NativeC10PrincipalPosition.splitAt cut first).symm.trans
    (NativeC10PrincipalPosition.splitAt atOther second)),Except.error.inj same⟩

theorem prices {es : List (Effect n)} {next : State n} {gs : List Nat}
    (stage : CodeC10HostBatch.stage query fees s es = some (next,gs)) :
    es.mapM (fun e => fees.gas e.instruction) = some gs := by
  induction es generalizing s gs with
  | nil => simp [CodeC10HostBatch.stage] at stage; rw [stage.2]; rfl
  | cons e es ih =>
    simp only [CodeC10HostBatch.stage,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at stage
    obtain ⟨_,_,head,_,_,tail,rfl,rfl⟩ := stage
    simp [List.mapM_cons,(CodeC10HostBatch.placed.mp head).2.1,ih tail]

theorem failed {cs : List Call} {err : Iroha.Err}
    (input : calls m d tr.host.rows = some cs) (rejected : run w cs = .error err)
    (ordered : tr.host.rows.mapM (fun e => project e.instruction) = some (ops (t.record xs))) :
    ∃ before row after e, journal t.s t.xs = before ++ row :: after ∧
      project e.instruction = some row.op ∧ Failure m d w tr cs err before.length e := by
  obtain ⟨_,left,e,right,pre,bad,post,mid,cut,seq,front,hit,acts,prior,fail,abort⟩ :=
    NativeC10Transaction.rejected input rejected
  have len := size ordered
  rw [cut,ops,List.length_map] at len
  have lt : left.length < (journal t.s t.xs).length := by
    change left.length < (journal (t.record xs).s (t.record xs).xs).length
    rw [← len]; simp
  obtain ⟨before,row,after,eq,pos,_⟩ := NativeC10Journal.locate lt
  change tr.host.rows.mapM _ = some ((journal t.s t.xs).map Row.op) at ordered
  rw [cut,eq] at ordered
  exact ⟨before,row,after,e,eq,NativeC10Journal.projectAt pos.symm ordered,
    left,right,pre,bad,post,mid,cut,pos.symm,seq,(size front).symm.trans pos.symm,
    front,hit,acts,prior,fail,abort⟩

def Located (files : List CodeC10Policy.Loaded) (table : CodeC10Dispatch.Table)
    (sessions : Sessions t.p) (policy : Policy t) (tr : View n) (audit : Audit) (raw : Bytes)
    (encoded : List Bytes) (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l call rest left right u z last a req site b, ∃ event : CodeC10Events.Event CodeC10HostFrame.Word String,
    WriterReceipt.Receipt t.d t.s t.xs before row after l call rest left right u z last a req ∧
    SharedSafety.Secure t.xs l rest last a.ticket.key req ∧
    FirstCustody.Evidence sessions t.d t.xs l rest a.ticket req ∧
    (t.m.word a.ticket)[left.length]? = some site ∧
    AssetBinding.bind AssetBindings.all site = some b ∧
    tr.host.packets[before.length]? = some (CodeC10Events.observed event) ∧
    CodeC10Events.Valid files event ∧
    CodeC10Coverage.Covered files table event.image event.card ∧
    CodeC10Receipt.Witness (SourceAudit.fromModel t.d t.m t.ticks) a.ticket left.length
      event.card site b row.op ∧ CodePublicFrame.Matches t.d.resolve row.op (CodeC10Events.service event) ∧
    FragmentWindows.Safe (channels policy tr audit raw encoded) policy.budget policy.width
      (t.p.secret a.ticket.key).val

def Sound (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) :=
  ∀ {n : Nat} {m : Layout n} {d : Domains} {w : Store} {t : Transcript n}
    {xs : List (Input n)} {s : State n} {query : Option Catalog} {fees : Pricing n}
    {names : CodePublicFrame.Names n} {lit : Literals} {sessions : Sessions t.p}
    {policy : Policy t} {plan : Plan n} {audit : Audit} {order : List Slice} {raw : Bytes},
    Checked files bundle names lit (t.record xs) → Audited sessions (events t.xs) →
    CodeC10HostBatch.prepared t.d.resolve xs → Valid change s.queued →
    screen policy plan order audit (observe m d w query fees s xs) = some raw →
    ∃ tr encoded cs err before row after e,
      observe m d w query fees s xs = some tr ∧ tr.outcome = some ⟨some err,[]⟩ ∧
      calls m d tr.host.rows = some cs ∧ run w cs = .error err ∧
      NativeC10Transaction.settle m d w tr.host.rows = some (w,⟨some err,[]⟩) ∧
      (∀ f ∈ audit.reads, f.1 = true) ∧ raw = captured audit.reads ∧ select plan.codec tr order = some raw ∧
      native plan tr = some encoded ∧
      FragmentSecrets.Safe (selection policy plan) (events t.xs)
        (channels policy tr audit raw encoded) policy.budget policy.width ∧
      tr.host.rows.mapM (fun e => project e.instruction) = some (ops (t.record xs)) ∧
      journal t.s t.xs = before ++ row :: after ∧ project e.instruction = some row.op ∧
      Failure m d w tr cs err before.length e ∧
      tr.host.rows.mapM (fun r => fees.gas r.instruction) = some tr.host.gas ∧
      (∃ g, tr.host.gas[before.length]? = some g ∧ fees.gas e.instruction = some g) ∧
      Located (t := t) files table sessions policy tr audit raw encoded before row after

theorem sound (coverage : CodeC10Coverage.Verified files bundle table) :
    Sound files bundle table := by
  intro n m d w t xs s query fees names lit sessions policy plan audit order raw
    checked seen ready valid pass
  obtain ⟨ok,tr,encoded,obs,out,clear,base,safe⟩ := accepted.mp pass
  obtain ⟨next,gas,cs,err,sent,input,rejected,settle,done,eq,selected,_⟩ :=
    NativeC10FailureOutput.rejected.mp ok
  have exactView := NativeC10Privacy.rejected sent input rejected
  cases Option.some.inj (obs.symm.trans exactView)
  let view : View n := ⟨⟨(xs.map Input.event).map CodeC10Events.observed,suffix s next,gas⟩,
    some ⟨some err,[]⟩⟩
  obtain ⟨staged,proj,post⟩ := CodeC10HostAudit.refinement (xs := xs) (r := t.record xs) coverage query fees checked rfl ready valid
  have rows : view.host.rows.mapM (fun e => project e.instruction) = some (ops (t.record xs)) := by
    change (suffix s next).mapM _ = _
    rw [suffix,(post _ _ sent).2.1,List.drop_left]
    exact proj
  obtain ⟨before,row,after,e,cut,projected,cause⟩ := failed (tr := view) (t := t) (xs := xs) input rejected rows
  have allPrices : view.host.rows.mapM (fun e => fees.gas e.instruction) = some gas := by
    change (suffix s next).mapM _ = _
    rw [suffix,(post _ _ sent).2.1,List.drop_left]
    exact prices (staged.symm.trans sent)
  have position : view.host.rows[before.length]? = some e := by
    obtain ⟨_,_,_,_,_,_,split,pos,_⟩ := cause
    exact NativeC10PrincipalPosition.splitAt split pos
  have cost := NativeC10PrincipalPosition.feeAt (fees := fees) allPrices position
  have cap : CodeC10Custody.Captured files bundle table := CodeC10Custody.captured coverage
  unfold CodeC10Custody.Captured at cap
  have h := (cap checked seen).1 before row after cut
  have coherent := CredentialBinding.coherent (PrincipalPrivacy.screened.mp
    (PrincipalPrivacy.accepted.mp base).1).1
  have paid : SharedSafety.accept t.d.users t.s t.xs (WriterAudit.permits t.d) = true :=
    Bool.and_eq_true_iff.mpr ⟨clear,checked.audit.audit⟩
  obtain ⟨l,call,rest,left,right,u,z,last,a,req,site,b,event,rc,secure,first,step,source,
    loc,live,covered,witness,frame⟩ := FirstCustody.recorded (run := t.record xs) (sessions := sessions) seen coherent paid h
  obtain ⟨delivery,_,hit,_⟩ := rc.browser
  have use : CredentialBinding.Uses (events t.xs) a.ticket.key := by
    refine .inl ⟨.browser delivery,?_⟩
    change _ ∈ events (t.record xs).xs
    rw [rc.history,events,List.filterMap_append]
    exact List.mem_append_left _ hit
  refine ⟨view,encoded,cs,err,before,row,after,e,exactView,rfl,input,rejected,settle,done,
    eq,selected,out,safe,rows,cut,projected,cause,allPrices,cost,l,call,rest,left,right,u,z,last,a,req,
    site,b,event,rc,secure,first,step,source,?_,live,covered,witness,frame,
    safe.signer _ (.inl use)⟩
  change ((t.record xs).calls.map CodeC10Events.observed)[before.length]? = _
  rw [List.getElem?_map,loc]
  rfl

theorem published : Sound compiled _root_.bundle targetCalls :=
  sound imageCoverage

/- Synthetic review of a handler error. The diagnostic contains "0p".
The quote contains "1", and the status contains "p". Neither contains
the private marker "1p". No live transaction or key is used. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem splitStatus :
    let tx : Transcript 3 := ⟨PermitFunding.people,
      ⟨fun _ => .unlimited,fun _ => 0,fun _ _ => 0⟩,[],DlmmAuditExamples.policy,
      WriterExample.model [] [],fun _ => none⟩
    let inputs : PrincipalAudit.Inputs tx.p :=
      fun _ => ⟨⟨id,id,id⟩,fun _ => ⟨[],[],[],[],none⟩,fun _ => []⟩
    let enc : NativeC10Privacy.Codec 3 :=
      ⟨⟨fun _ => none,fun q => some (ClientEcho.utf8 (toString q))⟩,fun _ => none,
        fun _ => some (ClientEcho.utf8 "policy")⟩
    let tr : View 3 := ⟨⟨[],[],[180]⟩,some ⟨some .policy,[]⟩⟩
    let parts : List Slice := [⟨.host (.price 0),2,1⟩,⟨.status,0,1⟩]
    let reads : Audit := ⟨[],[],[(true,ClientEcho.utf8 "0"),(true,ClientEcho.utf8 "p")]⟩
    let settings := fun k => (⟨id,inputs,k,2,[],[]⟩ : Policy tx)
    let release := fun secret => (⟨enc,[],[],[],⟨id,id,id⟩,⟨none,none,[secret]⟩,
      [],[secret],[]⟩ : Plan 3)
    screen (settings 1) (release "1p") parts reads (some tr) = some (ClientEcho.utf8 "0p") ∧
    screen (settings 2) (release "1p") parts reads (some tr) = none ∧
    screen (settings 2) (release "XQ") parts reads (some tr) = some (ClientEcho.utf8 "0p") := by
  decide +kernel

end SoraSwap.C10PrincipalRollback

open Lean in
run_elab do
  for name in #[
      `SoraSwap.C10PrincipalRollback.accepted,
      `SoraSwap.C10PrincipalRollback.noEvent,
      `SoraSwap.C10PrincipalRollback.size,
      `SoraSwap.C10PrincipalRollback.Failure.prefixes,
      `SoraSwap.C10PrincipalRollback.Failure.unique,
      `SoraSwap.C10PrincipalRollback.prices,
      `SoraSwap.C10PrincipalRollback.failed,
      `SoraSwap.C10PrincipalRollback.sound,
      `SoraSwap.C10PrincipalRollback.published,
      `SoraSwap.C10PrincipalRollback.splitStatus] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

