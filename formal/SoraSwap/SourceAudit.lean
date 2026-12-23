/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.HookEvidence
import SoraSwap.PostedBook

/-!
Transfer the successful effect audit to the independently calculated
permit function. Neither approval lines nor candidate instructions enter
the new permit function. The same evidence works at every history cut.
-/
namespace SoraSwap.SourceAudit
open SourceBatch (Inputs Tick predict)
open AssetIntent (Ticket)
open PostedHistory (Policy Batch batch posted)
open MultiSigner (Step)
open SignerTimeline (Population)
open WriterAmounts (Model Review)
open EffectAudit (batches accept)
open SignerAudit (inputs)
open Ledger (State)

variable {n : Nat} {p : Population} {d : Policy n} {m : Model n}
  {ticks : Ticket → Option (Tick n)} {s : State n} {b : Batch n}
  {xs l r : List (Step p n)} {env : Inputs n}

def fromModel (d : Policy n) (m : Model n) (ticks : Ticket → Option (Tick n)) : Inputs n :=
  ⟨d.network,d.users,d.resolve,m,ticks⟩

structure Reviewed (d : Policy n) (m : Model n) (ticks : Ticket → Option (Tick n))
    (s : State n) (xs : List (Step p n)) : Prop where
  source : Review d m
  audit : accept d.users s xs (WriterAudit.permits d) = true
  codec : ∀ k, p.fields k = BodyCodec.decode
  hooks : (posted s xs).all (HookEvidence.check d ticks) = true

theorem Reviewed.before (ok : Reviewed d m ticks s xs) (split : xs = l ++ r) :
    Reviewed d m ticks s l := by
  subst xs
  exact ⟨ok.source,EffectAudit.accept_prefix ok.audit,ok.codec,HookEvidence.initialSegment ok.hooks⟩

def calculate (env : Inputs n) (key : RequestBook.Ticket) : Option (Batch n) := do
  let t ← WriterBody.restore env.users key.1 key.2
  let ops ← predict env key.1 key.2
  return ⟨t.signature.root,some key,ops⟩

def Agrees (env : Inputs n) (b : Batch n) : Prop :=
  ∃ k q, b.tag = some (k,q) ∧ predict env k q = some b.ops ∧ calculate env (k,q) = some b

theorem occurrence (ok : Reviewed d m ticks s xs) (hit : b ∈ posted s xs) :
    Agrees (fromModel d m ticks) b := by
  obtain ⟨l,x,r,t,split,rfl,ran,active⟩ := EdHistory.occurrence hit
  obtain ⟨a,q,approved,tag,_,name,_⟩ := WriterAudit.released ok.audit ok.codec split ran active
  have read := WriterBody.restored approved tag
  have hook := HookEvidence.predicted (List.all_eq_true.mp ok.hooks _ hit) approved
  obtain ⟨k,req,atTag,_,issued⟩ := approved
  simp only [batch,tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at atTag
  obtain ⟨rfl,rfl⟩ := atTag
  have price : predict (fromModel d m ticks) a.ticket.key q.val = some x.inv.ops :=
    SourceBatch.exact ok.source issued read hook
  refine ⟨_,_,by simp [batch,tag],price,?_⟩
  have restored : WriterBody.restore (fromModel d m ticks).users a.ticket.key q.val = some a.ticket := read
  simp only [calculate,restored,price,Option.bind_eq_bind,Option.bind_some,batch,name,tag,Option.map_some]
  rfl

theorem transfer {old : EffectAudit.Permits n}
    (audit : accept env.users s xs old = true)
    (agree : ∀ b ∈ posted s xs, Agrees env b) :
    accept env.users s xs (predict env) = true := by
  simp only [accept,EffectAudit.replay,Bool.and_eq_true,List.all_eq_true] at audit ⊢
  refine ⟨audit.1,?_⟩
  intro x hit
  have allowed := audit.2 x hit
  obtain ⟨k,q,tag,price,_⟩ := agree (batch x) (List.mem_map_of_mem hit)
  cases actual : x.tag with
  | none => simp [batch,actual] at tag
  | some pair =>
    obtain ⟨j,req⟩ := pair
    simp only [batch,actual,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
    obtain ⟨rfl,rfl⟩ := tag
    simp only [EffectAudit.permitted,actual,Bool.and_eq_true,decide_eq_true_eq] at allowed ⊢
    exact ⟨allowed.1,price⟩

theorem rechecked (ok : Reviewed d m ticks s xs) :
    accept d.users s xs (predict (fromModel d m ticks)) = true := by
  exact transfer (env := fromModel d m ticks) ok.audit (fun _ => occurrence ok)

def keys (bs : List (Batch n)) := bs.filterMap Batch.tag

def reconstruct (env : Inputs n) (requests : List RequestBook.Ticket) :=
  requests.mapM (calculate env)

theorem ordered {bs : List (Batch n)} (agree : ∀ b ∈ bs, Agrees env b) :
    reconstruct env (keys bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨k,q,tag,_,exactBatch⟩ := agree b List.mem_cons_self
    have later := ih (fun y hit => agree y (List.mem_cons_of_mem _ hit))
    simp only [reconstruct,keys,List.filterMap_cons,tag,List.mapM_cons,exactBatch,
      Option.bind_eq_bind,Option.bind_some] at later ⊢
    rw [later]; rfl

end SoraSwap.SourceAudit
