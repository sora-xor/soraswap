/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RequestBook
import SoraSwap.EdHistory

/-!
Reconcile gross debits for selected product calls without restricting
the behavior of the remaining calls. A credit cannot erase a debit even
when both movements occur inside the same invocation.
-/
namespace SoraSwap.PostedBook
open PostedHistory (Batch batch posted)
open MultiSigner (Step events ledger)
open SignerTimeline (Population)
open RequestBook (Ticket book body sign remaining)
open BodyBook (Body)
open Ledger (State Asset)
open Accounting (sumFor)

variable {n : Nat} {p : Population} {s : State n} {xs : List (Step p n)}
  {users : MultiSigner.Directory} {allow : EffectAudit.Permits n} {select : String → Bool}
  {w : Fin n} {coin : Asset} {price : Body → Nat} {bs : List (Batch n)}

def used (select : String → Bool) (bs : List (Batch n)) : List Ticket :=
  (bs.filter fun b => select b.name).filterMap Batch.tag

def flow (select : String → Bool) (metric : Ledger.Action n → Nat) (coin : Asset) (bs : List (Batch n)) :=
  ((bs.filter fun b => select b.name).map fun b => sumFor coin metric b.ops).sum

def remainder (select : String → Bool) (s : State n) (xs : List (Step p n)) (price : Body → Nat) :=
  ((remaining xs (used select (posted s xs))).map (price ∘ body)).sum

def Exact (select : String → Bool) (metric : Ledger.Action n → Nat) (coin : Asset) (bs : List (Batch n))
    (amount : Ticket → Nat) :=
  ∀ b ∈ bs, select b.name = true →
    ∃ t, b.tag = some t ∧ sumFor coin metric b.ops = amount t

private theorem distinct (sha : SignerAudit.Hashes)
    (once : (bs.map (fun b => b.tag.bind (sign sha))).Nodup) :
    (used select bs).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    obtain ⟨fresh,later⟩ := List.nodup_cons.mp once
    have no := ih later
    by_cases take : select b.name = true
    · cases tag : b.tag with
      | none => simpa [used,take,tag] using no
      | some t =>
        have missing : t ∉ used select rest := by
          intro h
          obtain ⟨y,mem,eq⟩ := List.mem_filterMap.mp h
          apply fresh
          exact List.mem_map.mpr ⟨y,(List.mem_filter.mp mem).1,by simp [tag,eq]⟩
        simpa [used,take,tag] using List.nodup_cons.mpr ⟨missing,no⟩
    simpa [used,take] using no

theorem observed (audit : EffectAudit.accept users s xs allow = true) (select : String → Bool) :
    (used select (posted s xs)).Nodup ∧ used select (posted s xs) ⊆ book xs := by
  constructor
  · apply distinct p.sha
    simp only [posted,List.map_map]
    have same : (fun b : Batch n => b.tag.bind (sign p.sha)) ∘ batch = EffectAudit.message p.sha := by
      funext x
      cases tag : x.tag <;> simp [batch,tag,EffectAudit.message,sign]
    rw [same]
    simp only [EffectAudit.accept,EffectAudit.replay,Bool.and_eq_true,decide_eq_true_eq] at audit
    exact audit.1.2
  intro t mem
  obtain ⟨b,hit,tag⟩ := List.mem_filterMap.mp mem
  obtain ⟨l,x,r,z,split,rfl,ran,active⟩ := EdHistory.occurrence (List.mem_filter.mp hit).1
  obtain ⟨k,req,actual,_,⟨_,delivery,left,right,atEvent,_,same,_⟩,_⟩ :=
    EffectAudit.atCall audit split ran active
  simp only [batch,actual,Option.map_some,Option.some.injEq] at tag
  subst t
  rw [book,BodyBook.membership,List.mem_filterMap]
  refine ⟨.send k (.browser delivery),?_,by simp [RequestBook.browser,same]⟩
  have sent : SignerTimeline.Event.send k (.browser delivery) ∈ events l := by rw [atEvent]; simp
  simp [split,events] at sent ⊢
  exact .inl sent

theorem computed {metric : Ledger.Action n → Nat} {amount : Ticket → Nat}
    (exactly : Exact select metric coin bs amount) :
    flow select metric coin bs = ((used select bs).map amount).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have later := ih (fun y mem => exactly y (List.mem_cons_of_mem _ mem))
    by_cases take : select b.name = true
    · obtain ⟨t,tag,eq⟩ := exactly b List.mem_cons_self take
      simp [flow,used,take,tag,eq] at later ⊢
      exact later
    simpa [flow,used,take] using later

theorem reconcile (audit : EffectAudit.accept users s xs allow = true)
    (exactly : Exact select (Ledger.debit w) coin (posted s xs) (price ∘ body)) :
    RequestBook.limit price xs =
      flow select (Ledger.debit w) coin (posted s xs) + remainder select s xs price := by
  obtain ⟨once,seen⟩ := observed audit select
  rw [computed exactly]
  exact RequestBook.reconcile once seen price

private theorem total (w : Fin n) (coin : Asset) (s : State n) (xs : List (Step p n)) :
    (ledger s xs).balance coin w +
      ((posted s xs).map fun b => sumFor coin (Ledger.debit w) b.ops).sum =
    s.balance coin w + ((posted s xs).map fun b => sumFor coin (Ledger.credit w) b.ops).sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [show y :: ys = [y] ++ ys from rfl, PostedHistory.append,SharedSeries.ledger_append]
    simp only [List.map_append,List.sum_append]
    have one : (ledger s [y]).balance coin w +
        ((posted s [y]).map fun b => sumFor coin (Ledger.debit w) b.ops).sum =
        s.balance coin w + ((posted s [y]).map fun b => sumFor coin (Ledger.credit w) b.ops).sum := by
      rcases PrivateCount.single s y with empty | ⟨x,t,rfl,ran,_,eq⟩
      · rw [empty]
        cases y with
        | observe => rfl
        | invoke x =>
          change (Ledger.commit x.inv.auth s x.inv.ops).balance _ _ + _ = _
          unfold Ledger.commit
          cases h : Ledger.run x.inv.auth s x.inv.ops with
          | none => rfl
          | some t =>
            by_cases nil : x.inv.ops = []
            · simp [nil,Ledger.run] at h
              subst t; rfl
            exfalso
            have := PostedHistory.occurrence (p := p) (l := []) (r := []) rfl h nil
            simp [empty] at this
      rw [eq]
      change (Ledger.commit x.inv.auth s x.inv.ops).balance _ _ + _ = _
      simpa [Ledger.commit,ran,batch] using (Accounting.exact_batch coin w ran).1
    have later := ih (ledger s [y])
    omega

theorem balance (select : String → Bool) (w : Fin n) (coin : Asset) (s : State n)
    (xs : List (Step p n)) :
    let bs := posted s xs
    let other := fun name => !select name
    (ledger s xs).balance coin w + flow select (Ledger.debit w) coin bs +
      flow other (Ledger.debit w) coin bs =
    s.balance coin w + flow select (Ledger.credit w) coin bs + flow other (Ledger.credit w) coin bs := by
  have parts (metric : Ledger.Action n → Nat) (ys : List (Batch n)) :
      flow select metric coin ys + flow (fun name => !select name) metric coin ys =
        (ys.map fun b => sumFor coin metric b.ops).sum := by
    induction ys with
    | nil => rfl
    | cons b rest ih =>
      cases h : select b.name <;>
        simp [flow,h] at ih ⊢ <;> omega
  dsimp only
  rw [Nat.add_assoc,parts,Nat.add_assoc,parts]
  exact total w coin s xs

end SoraSwap.PostedBook
