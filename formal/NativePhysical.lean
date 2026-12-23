/- SPDX-License-Identifier: Apache-2.0 -/
import NativeDisclosureExample
import NativeRestart
import NativePhysicalTrace

/-!
Recover the signed permission at an arbitrary offset of the full
ledger trace, including when the same event value occurs repeatedly.
The two sides of the cut are retained in all three histories.
-/
namespace SoraSwap.NativePhysical

open Iroha (AccountId LedgerEvent)
open MultiSigner (Directory Step invocations)
open NativeScale (Layout Matches events)
open NativeEffects (Segment trace principal)
open NativeDirect (Row segments)
open NativePhysicalTrace (relevant)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeOwnerRules (Encoding restrict owner)
open NativeRealization (expected)
open SignerTimeline (Population Before)
open SignerAudit (inputs)
open EffectAudit (Permits)
open AssetAccess (Entry)

section
variable {n : Nat} {m : Layout n} {s t : Ledger.State n} {auth : Ledger.Admit n}
  {ops : List (Ledger.Op n)} {o : Ledger.Op n} {e : LedgerEvent}
  {p : Population} {entries : List Entry} {users : Directory} {xs : List (Step p n)}
  {allow : Permits n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {w v : Store} {rs : List Row} {cs : List Call} {f : Iroha.Ledger}

theorem active (m : Layout n) (ok : Ledger.step auth s o = some t) :
    relevant (m.event o) = true := by
  have valid : Ledger.allowed s o.asset o.action = true := by
    unfold Ledger.step at ok
    split at ok
    · rename_i yes
      exact (Bool.and_eq_true_iff.mp yes).2
    · contradiction
  cases act : o.action <;> simp [Layout.event,act,Ledger.allowed,relevant] at valid ⊢
  all_goals first | exact valid.2.1 | exact valid.2

theorem positive (m : Layout n) (ok : Ledger.run auth s ops = some t) :
    ∀ e ∈ ops.map m.event, relevant e = true := by
  induction ops generalizing s with
  | nil => simp
  | cons o ops ih =>
    obtain ⟨u,step,later⟩ := Option.bind_eq_some_iff.mp ok
    intro e mem
    rcases List.mem_cons.mp mem with head | tail
    · rw [head]
      exact active m step
    · exact ih later _ tail

/-- Mapping a split back to its row never requires event equality
    to determine which of two identical movements was submitted. -/
theorem rows {left right : List Segment} {r : Segment}
    (split : segments rs = left ++ r :: right) :
    ∃ a row b, rs = a ++ row :: b ∧ segments a = left ∧ row.segment = r ∧ segments b = right := by
  induction left generalizing rs with
  | nil =>
    cases rs with
    | nil => contradiction
    | cons row rs =>
      obtain ⟨head,tail⟩ := List.cons.inj split
      exact ⟨[],row,rs,rfl,rfl,head,tail⟩
  | cons x left ih =>
    cases rs with
    | nil => contradiction
    | cons row rs =>
      obtain ⟨head,tail⟩ := List.cons.inj split
      obtain ⟨a,y,b,rfl,first,op,after⟩ := ih tail
      exact ⟨row :: a,y,b,rfl,by rw [← head,← first]; rfl,op,after⟩

def Signed (entries : List Entry) (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) (allow : Permits n) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last final k req,
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    AssetTrace.Attributed entries x.inv.entry o ∧ m.event o = e ∧
    pre.filter relevant = events m (AssetHistory.journal s (invocations a)) ++ first.map m.event ∧
    post.filter relevant = last.map m.event ++ events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧
    SpendAudit.Origin k a req ∧ NativePermits.Delivery users a x.inv.entry k req ∧
    (∀ i, ¬ Before (MultiSigner.events xs) i (.key k)) ∧
    p.fields k req.val.body "authority" = some (Authority.Projection.authority chain (p.verification k)) ∧
    ∀ key, 0 < NativeWallet.paid key e → protect key.account = true →
      key.account = owner enc (p.verification k)

theorem signed {pre post : List LedgerEvent} {l : Iroha.Ledger}
    (position : NativePermits.Position entries users s xs (restrict p chain enc protect m allow)
      m l f (pre.filter relevant) e (post.filter relevant)) :
    Signed entries users s xs allow chain enc protect m pre e post := by
  obtain ⟨a,x,b,first,o,last,_,_,final,_,_,k,req,history,_,order,attribution,tag,permit,
    origin,delivery,hidden,run,_,_,_,_,_,before,here,after,_⟩ := position
  obtain ⟨permitted,authority,own⟩ := NativeOwnerRules.restrict_iff.mp permit
  refine ⟨a,x,b,first,o,last,final,k,req,history,order,run,attribution,here,before,after,tag,
    permitted,origin,delivery,hidden,authority,?_⟩
  rw [← here]
  exact own o (by rw [order]; simp)

def Located (w : Store) (cs : List Call) (rs : List Row) (v : Store)
    (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ left r right a c b x y, rs = left ++ r :: right ∧ cs = a ++ c :: b ∧
    Chain w a left x ∧ NativeProgram.Step x c r y ∧ Chain y b right v ∧
    pre = trace (segments left) ++ r.segment.prior ∧ r.segment.operation = e ∧
    post = r.segment.later ++ trace (segments right)

structure Report (entries : List Entry) (users : Directory) (s : Ledger.State n)
    (xs : List (Step p n)) (allow : Permits n) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call)
    (rs : List Row) (v : Store) : Prop where
  order : (trace (segments rs)).filter relevant = expected m s xs
  unique : ((EffectAudit.batches s (inputs xs)).map (EffectAudit.message p.sha)).Nodup
  each : ∀ pre e post, trace (segments rs) = pre ++ e :: post → relevant e = true →
    Located w cs rs v pre e post ∧ Signed entries users s xs allow chain enc protect m pre e post

theorem physical (exec : Chain w cs rs v)
    (report : NativeRealization.Report entries users s xs allow chain enc protect m w.numeric.ledger
      (NativeAdmissions.prepared w.numeric.ledger (trace (segments rs))) f (segments rs)
      v.numeric.ledger (fun _ => 0)) :
    Report entries users s xs allow chain enc protect m w cs rs v := by
  have all : ∀ e ∈ principal (segments rs), relevant e = true := by
    rw [← report.ordered]
    exact positive m (AssetReplay.reconstruct s (invocations xs))
  have none := fun k => Nat.eq_zero_of_le_zero (report.sideBound k)
  refine ⟨(NativePhysicalTrace.exact_trace report.native none all).trans report.ordered.symm,
    report.signed.permits.audit.unique,?_⟩
  intro pre e post cut keep
  obtain ⟨left,r,right,split,before,op,after,first,last⟩ :=
    NativePhysicalTrace.split report.native none all cut keep
  obtain ⟨a,row,b,order,rfl,rfl,rfl⟩ := rows split
  obtain ⟨earlier,c,later,x,y,seq,start,here,finish⟩ := exec.cut order
  refine ⟨⟨a,row,b,earlier,c,later,x,y,order,seq,start,here,finish,before,op,after⟩,?_⟩
  apply signed (l := NativeAdmissions.prepared w.numeric.ledger (trace (segments rs))) (f := f)
  rw [first,last,← op]
  exact (report.principalPosition _ _ _ split).2

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (xs : List (Step p n))
    (allow : Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (v : Store),
    AssetTrace.Mapped entries (invocations xs) → Matches m s w.numeric.ledger →
    LedgerScale.Safe m.scale s → LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs v →
    NativeDisclosure.audit (NativeDisclosure.verifier p) users allow chain enc protect m
      (NativeDisclosure.capture s (inputs xs) protect w.numeric.ledger rs cs) = true →
    Report entries users s xs allow chain enc protect m w cs rs v

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s xs allow chain enc protect m w cs rs v mapped start safe room exec pass
  rw [NativeDisclosure.equivalent] at pass
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).2).2
  obtain ⟨_,full,_⟩ := NativeExact.verified approved users s xs allow chain enc protect m
    w.numeric.ledger (segments rs) v.numeric.ledger mapped start safe room exec.history.segmented ok
  exact physical exec full


/-- A linked execution with no resets also has a chain witness. -/
theorem fixed (h : NativeProgram.Executes w cs rs v) : Chain w cs rs v := by
  simpa only [List.append_nil] using Chain.prepend h (.empty _)

end

namespace Reserve
variable {entries : List Entry}

open NativeFunding (initial payer vault transfer)
open NativeOwnerPayment (users history allow accepted encoding protect)
open NativePolicyExample (opening pay)
open NativeOwnerDelivery (delivery)
open NativeScaleExamples (m)
open SignedFunding (start root)

def Example (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ v,
    Located opening [pay] NativePolicyExample.rows v [] transfer [] ∧
    Signed entries users start (history e delivery) (allow (accepted delivery)) 369 encoding
      protect m [] transfer []

theorem accepted_payment (approved : AssetAccess.approved entries)
    (included : root ∈ AssetAccess.origins entries .transfer) : Example entries := by
  obtain ⟨e,mem,name,reach⟩ := (AssetAccess.origins_iff _).mp included
  have listed : root ∈ AssetAccess.origins [e] .transfer :=
    (AssetAccess.origins_iff _).mpr ⟨e,by simp,name,reach⟩
  have single : AssetAccess.approved [e] := List.all_eq_true.mpr fun x seen => by
    obtain rfl := List.mem_singleton.mp seen
    exact List.all_eq_true.mp approved _ mem
  obtain ⟨x,seen,_,test,v,exec,_⟩ := NativeDisclosureExample.example_accepted single listed
  have eq := List.mem_singleton.mp seen
  subst x
  have same : invocations (history e delivery) = invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  have report := verified approved users start (history e delivery) (allow (accepted delivery))
    369 encoding protect m opening [pay] NativePolicyExample.rows v
    (SignedFunding.mapped_payment mem reach (accepted delivery)) NativeFunding.matches_initial
    NativeFunding.safe (by rw [same]; exact NativeFunding.budget e) (fixed exec) ((test _).mpr rfl)
  exact ⟨e,mem,name,v,report.each [] transfer [] rfl (by decide +kernel)⟩

end Reserve
end SoraSwap.NativePhysical
