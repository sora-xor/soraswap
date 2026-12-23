/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLedger
import NativeEffects

/-!
Split the actual Iroha program trace at the handler's own principal event.
The same concrete executions supply the request, grant and auxiliary events
of each segment. Additional settlement writes are retained at their positions.
-/
namespace SoraSwap.NativeHandlerSegments

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open Iroha.Isi.Registry.Metadata (checks checks_within checks_ok)
open Iroha.Isi.Registry.LifecycleDefinition (Input ordinary direct register createLedger)
open NativeEffects (Segment)

section Program

variable {σ α β : Type}

/-- A successful first program hands its exact world to the continuation. -/
private theorem trace_bind (p : Prog σ α) (f : α → Prog σ β) (w : World σ) :
    (p >>= f).trace w = p.trace w ++
      match p.run w with
      | .error _ => []
      | .ok (a, m) => (f a).trace m := by
  change (p.bind f).trace w = _
  induction p generalizing w with
  | ret a => rfl
  | fail e => rfl
  | view k ih => exact ih w w
  | setFam s k ih => exact ih {w with fam := s}
  | setAuthz a k ih => exact ih {w with authz := a}
  | ledger e k ih =>
    simp only [Prog.bind, Prog.run, Prog.trace]
    cases h : e.apply w.ledger with
    | error _ => rfl
    | ok l => simp only [List.cons_append, ih]

private theorem quiet {p : Prog σ α} (within : p.Within {fam := true}) (w : World σ) :
    p.trace w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e mem
  have := within.trace_allows w e mem
  cases e <;> contradiction

private theorem trace_view (w : World σ) : view.trace w = [] := rfl
private theorem trace_set (s : σ) (w : World σ) : (setFam s).trace w = [] := rfl
private theorem trace_change (f : σ → σ) (w : World σ) : (modifyFam f).trace w = [] := rfl
private theorem trace_pure (a : α) (w : World σ) : (pure a : Prog σ α).trace w = [] := rfl
private theorem trace_check (c : Bool) (e : Err) (w : World σ) :
    (require c e).trace w = [] := by cases c <;> rfl
private theorem result_bind (x : Except Err α) (f : α → Except Err β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Bind.bind, Except.bind]
private theorem trace_read (f : W → Except Err α) (w : W) : (Numeric.read f).trace w = [] :=
  quiet (read_within _ _) w
private theorem run_read (f : W → Except Err α) (w : W) :
    (Numeric.read f).run w = (readResult (f w) : Prog State α).run w := rfl
private theorem trace_ledger (e : LedgerEvent) (w : World σ) : (ledger e).trace w = [e] := by
  simp only [ledger, Prog.trace]
  cases e.apply w.ledger <;> rfl
private theorem trace_observe (k : AssetKey) (w : W) : (observe k).trace w = [] :=
  quiet (observe_within _ rfl _) w
private theorem trace_guards (g : Isi.Registry.Metadata.Guards) (w : World σ) :
    (checks g).trace w = [] := quiet (checks_within _) w

end Program

private theorem trace_principal {p x y} (ok : (principal p).run x = .ok ((),y)) :
    (principal p).trace x = [.move p.source p.destination p.amount] := by
  unfold principal at ok ⊢
  simp only [bind_ok_iff, view_ok_iff, readResult_ok, require_ok_iff] at ok
  obtain ⟨_,_,⟨rfl,rfl⟩,rows,_,⟨args,rfl⟩,_,_,⟨ready,rfl⟩,_,m,paid,_⟩ := ok
  simp only [trace_bind, trace_view, run_view, args, readResult, run_pure,
    trace_pure, trace_check, run_require, ready, if_true, paid, trace_change, run_modifyFam,
    trace_observe, List.nil_append]
  rw [move, trace_ledger]
  split
  · rfl
  · split <;> simp [trace_observe, trace_pure]

private theorem trace_credit {s q w u} (ok : (credit s q).run w = .ok ((),u))
    {pair : AssetKey × Nat × Nat} (ready : creditPre w s q = .ok pair)
    {b} (settled : (settle pair.1).run w = .ok ((),b)) :
    (credit s q).trace w = (settle pair.1).trace w ++ [.mint pair.1 q] := by
  obtain ⟨other,m,l,pre,step,amount,write,_⟩ := (credit_ok ..).mp ok
  cases ready.symm.trans pre
  cases settled.symm.trans step
  have eq : (b.ledger.amount pair.1 == pair.2.1) = true := beq_iff_eq.mpr amount
  simp only [credit, trace_bind, trace_read, run_read, ready, readResult, run_pure,
    settled, trace_view, run_view, trace_check, run_require, eq, if_true, mint, trace_ledger,
    run_ledger, LedgerEvent.apply, write, trace_change, run_modifyFam, trace_observe,
    List.nil_append, List.append_nil]

private theorem trace_debit {s q w u} (ok : (debit s q).run w = .ok ((),u)) :
    ∃ k, Routing.resolve w.fam.routing w.ledger s = .ok k ∧
      (debit s q).trace w = (settle k).trace w ++ [.burn k q] := by
  obtain ⟨k,m,n,l,pre,settled,checked,write,_⟩ := (debit_ok ..).mp ok
  refine ⟨k, ?_, ?_⟩
  · simp only [result_bind, pure, Except.pure, Except.ok.injEq] at pre
    obtain ⟨_,route,_,_,rfl⟩ := pre
    exact route
  · simp only [debit, trace_bind, trace_read, run_read, pre, readResult, run_pure,
      settled, checked, trace_view, run_view, burn, trace_ledger, run_ledger,
      LedgerEvent.apply, write, trace_change, run_modifyFam, trace_observe,
      List.nil_append, List.append_nil]

theorem trace_burn {a k q w v src} (ok : (Burn.exec a k q).run w = .ok ((),v))
    (route : Routing.resolve w.fam.routing w.ledger k = .ok src) :
    (Burn.exec a k q).trace w = (settle src).trace w ++ [.burn src q] := by
  obtain ⟨known,auth,s,pre,body⟩ := (Burn.ok ..).mp ok
  obtain ⟨actual,again,events⟩ := trace_debit ((debit_ok ..).mpr body)
  have first : Routing.resolve w.fam.routing w.ledger k = .ok s := by
    simp only [ordinaryBurnPre, result_bind, pure, Except.pure, Except.ok.injEq] at pre
    obtain ⟨_,hs,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := pre
    simp only [routedSupply, result_bind, pure, Except.pure, Except.ok.injEq] at hs
    obtain ⟨_,_,_,_,_,resolved,_,_,rfl⟩ := hs
    exact resolved
  cases route.symm.trans first
  have eq := Native.resolve_again route again
  subst actual
  simp only [Burn.exec, trace_bind, trace_view, run_view, trace_check, run_require,
    known, auth, if_true, pre, readResult, trace_pure, run_pure, List.nil_append, events]

def mintRow (a : AccountId) (k : AssetKey) (q : Nat) (w n : W) (dst : AssetKey) : Segment :=
  ⟨(admit a k.account (some (k.definition,q))).trace w ++ (settle dst).trace n,
    .mint dst q, []⟩

theorem trace_mint {a k q w v r m n pair b}
    (ok : (Mint.exec a k q).run w = .ok ((),v))
    (pre : mintPre w k q = .ok r)
    (adm : (admit a k.account (some (k.definition,q))).run w = .ok ((),m))
    (token : (useMintability k.definition).run m = .ok ((),n))
    (ready : creditPre n r q = .ok pair)
    (settled : (settle pair.1).run n = .ok ((),b)) :
    (Mint.exec a k q).trace w = (mintRow a k q w n pair.1).trace := by
  obtain ⟨known,auth,_,_,_,pre',adm',policy,token',body⟩ := (Mint.ok ..).mp ok
  cases pre.symm.trans pre'
  cases adm.symm.trans adm'
  cases token.symm.trans token'
  have payment := trace_credit ((credit_ok ..).mpr body) ready settled
  have cache : (useMintability k.definition).trace m = [] :=
    quiet (mutate_within _ rfl _) _
  simp only [Mint.exec, trace_bind, trace_view, run_view, trace_check, run_require, known,
    auth, if_true, pre, readResult, trace_pure, run_pure, adm, trace_read, run_read,
    policy, cache, token, payment, List.nil_append, mintRow, Segment.trace, List.append_assoc]

theorem trace_register {a i id w u} (ok : (register a i id).run w = .ok ((),u)) :
    (register a i id).trace w = [.define i.id i.spec] := by
  unfold register at ok ⊢
  simp only [bind_ok_iff, view_ok_iff] at ok
  obtain ⟨_,_,⟨rfl,rfl⟩,_,m,before,_,n,next,_,p,storage,_,r,create,_,s,base,
    _,t,home,_,j,installed,_,b,bindings,_⟩ := ok
  simp only [trace_bind, trace_view, run_view, trace_guards, before, trace_set, next,
    storage, create, base, home, installed, bindings, List.nil_append, List.append_nil]
  exact trace_ledger _ _

/-! Transfer reservation changes family state. Settlement and the possible
    persistence writes must be read from the actual intermediate worlds. -/
private theorem trace_wrap {a call p w entry z}
    (reserved : ReservedFor a call p w entry)
    (body : (applyPlan p false).run entry = .ok ((),z)) :
    (wrap a call p).trace w = (applyPlan p false).trace entry := by
  obtain ⟨flushed,held,occ,flush,prep,rfl⟩ := reserved
  let start : W := {w with fam := {w.fam with
    maintenance := {w.fam.maintenance with transcripts := []}, transcript := flushed}}
  let enter : W := {start with fam := {start.fam with transcript := held}}
  have cleared : (Transcript.flush transcriptLens maintenanceLens).run w = .ok ((),start) :=
    (Transcript.flush_ok ..).mpr ⟨flushed,flush,rfl⟩
  have entered :
      (Transcript.prepareState transcriptLens a call [p.toTranscript]).run start = .ok (occ,enter) :=
    (Transcript.prepareState_ok ..).mpr ⟨held,prep,rfl⟩
  have reset := quiet (Transcript.flush_within transcriptLens maintenanceLens _ rfl) w
  have stage : (Transcript.prepareState transcriptLens a call [p.toTranscript]).trace start = [] := by
    apply quiet
    unfold Transcript.prepareState
    effects [readResult_within, Prog.Within.setFam (by rfl)]
  change (applyPlan p false).run enter = _ at body
  simp only [wrap, Transcript.wrap, trace_bind, cleared, entered, reset, stage, body,
    trace_change, run_modifyFam, trace_pure, List.nil_append, List.append_nil]
  rfl

def record (p : Plan) : Prog State Unit :=
  if shouldRecord p then recordPayment p else pure ()

def applyRow (p : Plan) (entry r n y : W) : Segment :=
  ⟨(record p).trace entry ++ (settle p.source).trace r ++ (settle p.destination).trace n,
   .move p.source p.destination p.amount, (persistPlan p).trace y⟩

private theorem trace_apply {p entry r n x y z}
    (ok : (applyPlan p false).run entry = .ok ((),z))
    (noted : Recorded p entry r)
    (src : (settle p.source).run r = .ok ((),n))
    (dst : (settle p.destination).run n = .ok ((),x))
    (pay : (principal p).run x = .ok ((),y)) :
    (applyPlan p false).trace entry = (applyRow p entry r n y).trace := by
  unfold Recorded at noted
  cases hc : current entry p with
  | error _ => simp [applyPlan, run_read, hc, readResult] at ok
  | ok value =>
    simp only [applyPlan, Bool.not_false, if_true, trace_bind, trace_read, run_read, hc,
      readResult, run_pure, trace_pure, List.nil_append]
    cases recd : shouldRecord p <;>
      simp only [recd, Bool.false_eq_true, if_false, if_true] at noted <;>
      simp only [Bool.false_eq_true, if_true, if_false, trace_bind, noted, src, dst,
        pay, trace_principal pay, applyRow, record, recd, Segment.trace, List.append_assoc,
        List.cons_append, List.nil_append]

def prepareSend (a : AccountId) (s : AssetKey) (t : AccountId) (q : Nat) : Prog State Plan :=
  let dst : AssetKey := ⟨t,s.definition,.global⟩
  prepare a s dst q false (ordinaryReceive a dst q) .payment none

def transferRow (a : AccountId) (s : AssetKey) (t : AccountId) (q : Nat)
    (w : W) (p : Plan) (entry r n y : W) : Segment :=
  ⟨(prepareSend a s t q).trace w ++ (applyRow p entry r n y).prior,
    .move p.source p.destination q, (persistPlan p).trace y⟩

theorem trace_transfer {a s t q w p prepared call entry r n x y z checked}
    (owner : transferOwner w a s = .ok checked)
    (prep : Prepared a s ⟨t,s.definition,.global⟩ q false
      (ordinaryReceive a ⟨t,s.definition,.global⟩ q) .payment none w p prepared)
    (hash : lookup prepared.fam.callHash .policy = .ok call)
    (reserved : ReservedFor a call p prepared entry)
    (body : (applyPlan p false).run entry = .ok ((),z))
    (noted : Recorded p entry r)
    (src : (settle p.source).run r = .ok ((),n))
    (dst : (settle p.destination).run n = .ok ((),x))
    (pay : (principal p).run x = .ok ((),y))
    (qty : p.amount = q) :
    (Transfer.exec a s t q).trace w = (transferRow a s t q w p entry r n y).trace := by
  have first : (prepareSend a s t q).run w = .ok (p,prepared) := (prepare_ok ..).mpr prep
  change (do
    let _ ← Numeric.read (fun w => transferOwner w a s)
    let p ← prepareSend a s t q
    let hash ← Numeric.read (fun w => lookup w.fam.callHash .policy)
    wrap a hash p).trace w = _
  simp only [trace_bind, trace_read, run_read, owner, readResult, run_pure, first, hash,
    List.nil_append]
  rw [trace_wrap reserved body, trace_apply body noted src dst pay]
  simp only [Segment.trace, transferRow, applyRow, qty, List.append_assoc]

/-- The registration family and numeric family use different worlds. Keep
    that type and the handler itself as indices so a grant for another call
    cannot be substituted for the execution that produced this segment. -/
inductive Posting : {σ : Type} → Prog σ Unit → World σ → World σ → Segment → Prop
  | send {a s t q w u p prepared call entry r n x y z}
      (prep : Prepared a s ⟨t,s.definition,.global⟩ q false
        (ordinaryReceive a ⟨t,s.definition,.global⟩ q) .payment none w p prepared)
      (hash : lookup prepared.fam.callHash .policy = .ok call)
      (reserved : ReservedFor a call p prepared entry)
      (body : (applyPlan p false).run entry = .ok ((),z))
      (noted : Recorded p entry r)
      (src : (settle p.source).run r = .ok ((),n))
      (dst : (settle p.destination).run n = .ok ((),x))
      (pay : (principal p).run x = .ok ((),y))
      (persist : (persistPlan p).run y = .ok ((),z)) (out : u.ledger = z.ledger)
      (qty : p.amount = q) (recipient : p.destination.account = t)
      (asset : p.destination.definition = s.definition)
      (grant : Native.Principal.Authorized p.source ⟨w,a,s,q,false⟩) :
      Posting (Transfer.exec a s t q) w u (transferRow a s t q w p entry r n y)
  | mint {a k q w u r m n pair b}
      (pre : mintPre w k q = .ok r)
      (admitted : (admit a k.account (some (k.definition,q))).run w = .ok ((),m))
      (token : (useMintability k.definition).run m = .ok ((),n))
      (ready : creditPre n r q = .ok pair)
      (settled : (settle pair.1).run n = .ok ((),b))
      (grant : supplyAuthority w a k true = true) (positive : q ≠ 0)
      (route : Routing.resolve w.fam.routing w.ledger k = .ok pair.1) :
      Posting (Mint.exec a k q) w u (mintRow a k q w n pair.1)
  | burn {a k q w u src b}
      (grant : supplyAuthority w a k false = true)
      (route : Routing.resolve w.fam.routing w.ledger k = .ok src)
      (settled : (settle src).run w = .ok ((),b)) :
      Posting (Burn.exec a k q) w u ⟨(settle src).trace w, .burn src q, []⟩
  | register {a i w u}
      (checks : Isi.Registry.LifecycleDefinition.accepted w a i none)
      (grant : (w.fam.geometry.context.genesis &&
        (w.fam.domains ("genesis","universal")).isSome) = true ∨
        i.domain.bind w.fam.domains = some a) :
      Posting (ordinary a i) w u ⟨[], .define i.id i.spec, []⟩
  | registerSpace {a i id w u}
      (checks : Isi.Registry.LifecycleDefinition.accepted w a i (some id))
      (grant : Isi.Registry.LifecycleNamespace.owner w.fam.dir id = .ok (some a) ∧
        w.fam.geometry.txRoute = some id ∧ w.fam.geometry.worldRoute = some id) :
      Posting (direct a i id) w u ⟨[], .define i.id i.spec, []⟩

inductive Grant : Ledger → Segment → Ledger → Prop
  | issued {σ : Type} {p : Prog σ Unit} {w u : World σ} {r : Segment}
      (handler : Native.Handler p) (ok : p.run w = .ok ((),u)) (posting : Posting p w u r)
      (actual : p.trace w = r.trace) : Grant w.ledger r u.ledger

inductive Segmented : Ledger → List Segment → Ledger → Prop
  | empty (l) : Segmented l [] l
  | cons {l m v r rows} (first : Grant l r m) (tail : Segmented m rows v) :
      Segmented l (r :: rows) v

variable {l m v : Ledger} {r : Segment} {rows : List Segment} {es : List LedgerEvent}

theorem Grant.replayed (h : Grant l r m) : replay r.trace l = .ok m := by
  cases h with
  | issued _ ok _ actual => rw [← actual]; exact run_replay ok

/-- Replay separates the auxiliary events on both sides of the selected
    principal event, including a possible post-transfer maintenance step. -/
theorem Grant.split (h : Grant l r m) :
    ∃ x y, replay r.prior l = .ok x ∧ r.operation.apply x = .ok y ∧
      replay r.later y = .ok m := by
  have ok := h.replayed
  rw [Segment.trace, replay_append] at ok
  cases start : replay r.prior l with
  | error _ => simp [start] at ok
  | ok x =>
    rw [start] at ok
    obtain ⟨y,main,tail⟩ := replay_cons_ok ok
    exact ⟨x,y,rfl,main,tail⟩

theorem Segmented.toBatch (h : Segmented l rows v) :
    Native.Batch l (NativeEffects.trace rows) v := by
  induction h with
  | empty => exact .empty _
  | @cons l m v r rows first _ ih =>
    change Native.Batch l (r.trace ++ NativeEffects.trace rows) v
    cases first with
    | issued handler ok _ actual =>
      rw [← actual]
      exact .cons handler ok ih

theorem Segmented.replayed (h : Segmented l rows v) :
    replay (NativeEffects.trace rows) l = .ok v := by
  induction h with
  | empty => rfl
  | @cons l m v r rows first _ ih =>
    change replay (r.trace ++ NativeEffects.trace rows) l = _
    rw [replay_append, first.replayed]
    exact ih

/-- No segmentation is required from the caller. Each selected operation
    and its exact trace position follow from this very program execution. -/
theorem posting {σ : Type} {p : Prog σ Unit} {w u : World σ}
    (handler : Native.Handler p) (ok : p.run w = .ok ((),u)) :
    ∃ r, Posting p w u r ∧ p.trace w = r.trace := by
  cases handler with
  | register a i =>
    have checked := ((Isi.Registry.LifecycleDefinition.ordinary_ok ..).mp ok).1
    exact ⟨_, .register checked (Isi.Registry.LifecycleDefinition.ordinary_authority ok),
      trace_register (id := none) ok⟩
  | registerSpace a i id =>
    have checked := ((Isi.Registry.LifecycleDefinition.direct_ok ..).mp ok).1
    exact ⟨_, .registerSpace checked (Isi.Registry.LifecycleDefinition.direct_authority ok),
      trace_register (id := some id) ok⟩
  | burn =>
    obtain ⟨auth,_,_,src,b,_,_,route,_,settled,_⟩ := Native.burn_target ok
    exact ⟨_, .burn auth route settled, trace_burn ok route⟩
  | mint =>
    obtain ⟨auth,pos,_,_,_,pair,b,pre,adm,token,ready,settled,_,_,route,_⟩ := Native.mint_target ok
    exact ⟨_, .mint pre adm token ready settled auth pos route,
      trace_mint ok pre adm token ready settled⟩
  | send a s t q =>
    obtain ⟨_,plan,prepared,call,owner,prep,hash,wrapped⟩ := (Transfer.ok ..).mp ok
    obtain ⟨flushed,held,occ,z,flush,reserve,body,out⟩ := wrapped
    obtain ⟨r,n,x,y,noted,src,dst,pay,persist⟩ := applyPlan_window body
    obtain ⟨payer,asset,recipient,definition,amount,_,stable⟩ := Native.prepared_ids prep
    obtain ⟨checked,route,auth⟩ := Transfer.authority _ _ _ _ _ _ ok
    have grant : Native.Principal.Authorized plan.source ⟨w,a,s,q,false⟩ :=
      ⟨Transfer.positive ok,payer.symm,asset.symm,checked,route,auth,
        fun fixed => (stable _ fixed route).symm⟩
    have reserved : ReservedFor a call plan prepared
        {prepared with fam := {prepared.fam with
          maintenance := {prepared.fam.maintenance with transcripts := []}, transcript := held}} :=
      ⟨flushed,held,occ,flush,reserve,rfl⟩
    exact ⟨_, .send prep hash reserved body noted src dst pay persist (by rw [out])
      amount recipient definition grant,
      trace_transfer owner prep hash reserved body noted src dst pay amount⟩

theorem batch (h : Native.Batch l es v) :
    ∃ rows : List Segment, Segmented l rows v ∧ NativeEffects.trace rows = es ∧
      replay es l = .ok v := by
  induction h with
  | empty => exact ⟨[], .empty _, rfl, rfl⟩
  | @cons σ p w u es v handler ok _ ih =>
    obtain ⟨rows,tail,back,ran⟩ := ih
    obtain ⟨r,one,actual⟩ := posting handler ok
    refine ⟨r :: rows, .cons (.issued handler ok one actual) tail, ?_, ?_⟩
    · change r.trace ++ NativeEffects.trace rows = _
      rw [← actual, back]
    · rw [replay_append, run_replay ok]
      exact ran

end SoraSwap.NativeHandlerSegments

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeHandlerSegments.posting, `SoraSwap.NativeHandlerSegments.batch,
      `SoraSwap.NativeHandlerSegments.Grant.replayed, `SoraSwap.NativeHandlerSegments.Grant.split,
      `SoraSwap.NativeHandlerSegments.Segmented.toBatch,
      `SoraSwap.NativeHandlerSegments.Segmented.replayed] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked exact handler traces, grants and principal positions for every native batch"
