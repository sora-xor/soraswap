/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorAudit

/-! Fix the public inputs, policy decisions, selected vault balances,
the current block/program counters and this beneficiary's epoch counter.
Other counters, all other programs and unrelated assets may differ. -/
namespace SoraSwap.SponsorPrivacy

open SigningFiles (Bytes)
open SponsorCapacity (Book Cell Terms Budget keys windows check room debit write)
open SponsorPolicy (Request)
open SponsorFlows (Decisions one run)
open SponsorPayment (Host Store post)
open FeeLimits (Bill charges)
open ManifestFees (Charge)
open SponsorSettlement (Result execute)

def Same (q : Request) (b : Budget) (c d : Cell) :=
  c.vault = d.vault ∧ ∀ w ∈ keys q b, c.spent w = d.spent w

def Agree (t : Terms) (q : Request) (s u : Book) (xs : List Charge) :=
  ∀ x ∈ xs, ∀ b, t.lookup q.program q.revision x.asset = some b →
    Same q b (s q.program x.asset) (u q.program x.asset)

variable {q : Request} {b : Budget} {t : Terms} {f : Decisions} {s u v : Book}
    {x : Charge} {xs : List Charge} {c d : Cell}

theorem rooms (same : Same q b c d) (amount : Nat) : room q b c amount = room q b d amount := by
  have block := same.2 (.block q.height) (by simp [keys])
  have program := same.2 (.program (SponsorCapacity.epoch q b)) (by simp [keys])
  have user := same.2 (.user (SponsorCapacity.epoch q b) q.user) (by simp [keys])
  simp [room,windows,same.1,block,program,user]

theorem group (eq : Agree t q s u xs) (mem : x ∈ xs) (amount : Nat) :
    check t q s x.asset amount = check t q u x.asset amount := by
  cases e : t.lookup q.program q.revision x.asset with
  | none => simp [check,e]
  | some b => simp [check,e,rooms (eq x mem b e)]

theorem quoted {policy : SponsorPolicy.Policy} {bill : Bill}
    (eq : Agree t q s u (FeeDraft.components bill)) :
    SponsorAdmission.accepts policy t q s bill = SponsorAdmission.accepts policy t q u bill := by
  simp only [SponsorAdmission.accepts,SponsorAdmission.groups]
  apply congrArg (fun test : Bool => SponsorPolicy.resolve policy q && FeeLimits.allowed q.intent.limits bill && test)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun yes y mem => by rw [← group eq mem]; exact yes y mem,
    fun yes y mem => by rw [group eq mem]; exact yes y mem⟩

theorem tail (eq : Agree t q s u (x :: xs)) (b : Budget) :
    Agree t q (write q s x.asset b x.amount) (write q u x.asset b x.amount) xs := by
  intro y mem budget found
  obtain ⟨vault,counters⟩ := eq y (List.mem_cons_of_mem _ mem) budget found
  by_cases k : y.asset = x.asset
  · unfold write
    rw [ite_eq_left (And.intro rfl k),ite_eq_left (And.intro rfl k)]
    simp only [SponsorCapacity.increment,Same]
    refine ⟨by rw [vault],?_⟩
    intro w used
    rw [counters w used]
  · simpa [write,k] using (show Same q budget (s q.program y.asset) (u q.program y.asset)
      from ⟨vault,counters⟩)

theorem transfer (eq : Agree t q s u (x :: xs)) (ok : one f t q s x = some v) :
    ∃ w, one f t q u x = some w ∧ Agree t q v w xs := by
  obtain ⟨auth,limits,paid⟩ := SponsorFlows.singleton.mp ok
  obtain ⟨b,h⟩ := SponsorCapacity.charged.mp paid
  have same := eq x List.mem_cons_self b h.budget
  refine ⟨write q u x.asset b x.amount,
    SponsorFlows.singleton.mpr ⟨auth,limits,SponsorCapacity.charged.mpr ⟨b,?_⟩⟩,
    by rw [h.changed]; exact tail eq _⟩
  have cap := (SponsorCapacity.exact.mp ((rooms same x.amount) ▸
    (SponsorCapacity.exact.mpr h.capacity) : room q b (u q.program x.asset) x.amount = true))
  exact ⟨h.globalAsset,h.budget,cap,by rw [← same.1]; exact h.reduced,rfl⟩

theorem feasible (eq : Agree t q s u xs) (ok : run f t q s xs = some v) :
    ∃ w, run f t q u xs = some w := by
  induction xs generalizing s u with
  | nil => exact ⟨u,rfl⟩
  | cons x xs ih =>
    obtain ⟨mid,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨next,step,more⟩ := transfer eq h
    obtain ⟨w,h₁⟩ := ih more rest
    exact ⟨w,Option.bind_eq_some_iff.mpr ⟨_,step,h₁⟩⟩

theorem symmetric (eq : Agree t q s u xs) : Agree t q u s xs := by
  intro y mem b found
  have h := eq y mem b found
  exact ⟨h.1.symm,fun w k => (h.2 w k).symm⟩

variable {n : Nat} {h : Host n} {a z : Store n} {bill : Bill}

theorem observable {l : Ledger.State n} :
    (post h q a bill).map Store.ledger = some l ↔
    SponsorPayment.ready h ∧ q.intent.sponsor = some (q.program,q.revision) ∧
    (∃ w, run h.decisions h.terms q a.book (charges bill) = some w) ∧
    Ledger.run h.authorize a.ledger (FeeLedger.ops h.layout none bill) = some l := by
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨u,ok,rfl⟩
    have paid := SponsorPayment.exact.mp ok
    exact ⟨by simp only [SponsorPayment.ready,Bool.and_eq_true,beq_iff_eq]; exact ⟨paid.slot,paid.owner⟩,
      paid.selected,⟨_,paid.debits⟩,paid.movement⟩
  · rintro ⟨ready,selected,⟨book,run⟩,moved⟩
    simp [SponsorPayment.ready] at ready
    exact ⟨⟨book,l⟩,SponsorPayment.exact.mpr ⟨ready.1,ready.2,selected,run,moved⟩,rfl⟩

theorem ledger (eq : Agree h.terms q a.book z.book (charges bill)) (same : a.ledger = z.ledger) :
    (post h q a bill).map Store.ledger = (post h q z bill).map Store.ledger := by
  have paths : (∃ w, run h.decisions h.terms q a.book (charges bill) = some w) ↔
      ∃ w, run h.decisions h.terms q z.book (charges bill) = some w :=
    ⟨fun ⟨_,ok⟩ => feasible eq ok,fun ⟨_,ok⟩ => feasible (symmetric eq) ok⟩
  apply Option.ext
  intro l
  rw [observable,observable,same,paths]

def visible (y : Result n) := (y.store.ledger,y.bill,y.receipt)

theorem receipt {src : RejectionSource.Source} {sel : SponsorReceipt.Selection}
    {prep : RejectionWrites.Preparation} {meter : FeeSchedule.Meter}
    (eq : Agree h.terms (SponsorReceipt.request src sel) a.book z.book (charges bill))
    (same : a.ledger = z.ledger) :
    (execute h src sel a prep meter bill).map visible =
      (execute h src sel z prep meter bill).map visible := by
  have e := ledger eq same
  unfold execute
  split
  · rfl
  · cases left : post h (SponsorReceipt.request src sel) a bill <;>
      cases right : post h (SponsorReceipt.request src sel) z bill <;>
      simp [left,right,visible] at e ⊢ <;> assumption

end SoraSwap.SponsorPrivacy
