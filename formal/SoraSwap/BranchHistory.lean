/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchReceipt

/-!
A mixed history can use a different product pre-state for each request.
Bind by the full request and credential, never a digest alone. Reject a
duplicate or a missing calculation instead of silently shortening the list.
-/
namespace SoraSwap.BranchHistory
open BranchReceipt (Frames calculate Valid)
open BranchDirect (Ready)
open SiteCandidates (Context candidates forget)
open SourceBatch (Inputs)
open PostedHistory (Policy Batch lookup posted)
open SourceAudit (Reviewed keys fromModel)
open SourceReplay (requests)
open SiteJournal (payments)
open SiteReplay (History applyBatch)
open RequestBook (Ticket)
open Ledger (State)
open MultiSigner (Step ledger)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {env : Inputs n} {e : Context n} {ks : List Ticket}
  {d : Policy n} {fs : Frames n} {s s' : State n}
  {bs : List (Batch n)} {xs l r : List (Step p n)} {hs : History n}
  {model : WriterAmounts.Model n} {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}

def read (e : Context n) (fs : Frames n) (ks : List Ticket) :=
  if ks.Nodup then ks.mapM (fun k => calculate e k (fs k)) else none

def replay (e : Context n) (fs : Frames n) (s : State n) (ks : List Ticket) := do
  let hs ← read e fs ks
  return (hs,← applyBatch s hs.flatten)

def Consistent (fs : Frames n) (d : Policy n) (bs : List (Batch n)) :=
  ∀ b ∈ bs, ∃ k, b.tag = some k ∧ Valid d b (fs k)

theorem ordered (ready : Ready env.model.entries env.model.table env.model.functions)
    (users : env.users = d.users) (resolve : env.resolve = d.resolve)
    (ok : ∀ b ∈ bs, SourceAudit.Agrees env b ∧ b.ops ≠ [] ∧ ∃ a, lookup d b = some a) :
    (keys bs).mapM (fun k => calculate (forget env) k (fs k)) = some (bs.map Batch.ops) ↔
      Consistent fs d bs := by
  induction bs with
  | nil => simp [keys,Consistent]
  | cons b bs ih =>
    obtain ⟨agree,active,a,approval⟩ := ok b List.mem_cons_self
    obtain ⟨k,q,tag,_⟩ := agree
    have tail := ih (fun x h => ok x (List.mem_cons_of_mem _ h))
    rw [show keys (b :: bs) = (k,q) :: keys bs by simp [keys,tag],List.mapM_cons,List.map_cons]
    have one := BranchReceipt.decision (input := fs (k,q)) ready users resolve
      (ok b List.mem_cons_self).1 active approval tag
    constructor
    · intro all
      obtain ⟨_,head,rest⟩ := Option.bind_eq_some_iff.mp all
      obtain ⟨_,later,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      intro x mem
      rcases List.mem_cons.mp mem with rfl|seen
      · exact ⟨_,tag,one.mp head⟩
      exact tail.mp later x seen
    intro valid
    obtain ⟨key,atKey,hit⟩ := valid b List.mem_cons_self
    have same := Option.some.inj (atKey.symm.trans tag)
    subst key
    rw [one.mpr hit,tail.mpr (fun x h => valid x (List.mem_cons_of_mem _ h))]
    rfl

theorem batch_iff (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) :
    read (forget (fromModel d model ticks)) fs (requests s xs) = some (payments s xs) ↔
      Consistent fs d (posted s xs) := by
  rw [read,ite_eq_left (SourceReplay.verified ok).unique]
  apply ordered (env := fromModel d model ticks) ready rfl rfl
  intro b mem
  have agree := SourceAudit.occurrence ok mem
  obtain ⟨l,x,r,t,cut,rfl,ran,active⟩ := EdHistory.occurrence mem
  obtain ⟨a,approved⟩ := WriterAudit.approved ok.audit ok.codec cut ran active
  exact ⟨agree,active,a,PostedHistory.lookup_iff.mpr approved⟩

theorem ledger_iff (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) :
    replay (forget (fromModel d model ticks)) fs s (requests s xs) =
      some (payments s xs,ledger s xs) ↔ Consistent fs d (posted s xs) := by
  rw [← batch_iff ready ok,replay]
  constructor
  · intro yes
    obtain ⟨_,read,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact read
  intro found
  rw [found]
  simp only [Option.bind_eq_bind,Option.bind_some,(SiteJournal.member (SourceReplay.verified ok)).2]
  rfl

theorem prefixResult (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) (consistent : Consistent fs d (posted s xs))
    (split : xs = l ++ r) :
    replay (forget (fromModel d model ticks)) fs s (requests s l) =
      some (payments s l,ledger s l) := by
  apply (ledger_iff ready (ok.before split)).mpr
  intro b hit
  apply consistent b
  rw [split,PostedHistory.append]
  exact List.mem_append_left _ hit

theorem sound (ok : replay e fs s ks = some (hs,s')) :
    hs ∈ SiteReplay.histories e s ks ∧ applyBatch s hs.flatten = some s' := by
  obtain ⟨ys,tags,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,run,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  unfold read at tags
  split at tags
  · rename_i once
    refine ⟨SiteReplay.exact.mpr ⟨once,(SiteReplay.together once).mp ?_,_,run⟩,run⟩
    clear run ok rest
    induction ks generalizing hs with
    | nil => cases tags; trivial
    | cons k ks ih =>
      rw [List.mapM_cons] at tags
      obtain ⟨_,one,left⟩ := Option.bind_eq_some_iff.mp tags
      obtain ⟨_,tail,same⟩ := Option.bind_eq_some_iff.mp left
      cases same
      have good := BranchReceipt.sound one
      exact ⟨good.1,good.2,ih (List.nodup_cons.mp once).2 tail⟩
  contradiction

end SoraSwap.BranchHistory
