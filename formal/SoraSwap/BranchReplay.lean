/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchPlan
import SoraSwap.SiteStatement

/-!
Advance the product book from a credential and complete canonical request.
The product calculation receives the decoded ticket and the account for
this request only. A successful nonempty price must independently pass
the source path, operand and quantity checks.
-/
namespace SoraSwap.BranchReplay
open BranchPlan (Reader Matches)
open SiteCandidates (Context candidates forget)
open RequestBook (Ticket)
open SourceBatch (Inputs predict)
open SiteReplay (History Realizable)
open PostedHistory (Policy Batch lookup scan posted)
open Ledger (Op State)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open SourceReplay (requests)
open SourceAudit (keys)

variable {n : Nat} {α : Type} {p : Population} {env : Inputs n} {e : Context n}
  {run : Reader n α} {step : Policy n → α → Batch n → Option α} {enabled : String → Bool}
  {d : Policy n} {u v : α} {key : Ticket} {b : Batch n} {bs : List (Batch n)}
  {s : State n} {xs : List (Step p n)} {ops : List (Op n)} {ks : List Ticket}

def select (run : Reader n α) (e : Context n) (u : α) (key : Ticket) := do
  let t ← WriterBody.restore e.users key.1 key.2
  let (ops,v) ← run e.resolve (e.users key.1).account u t
  if ops ≠ [] ∧ ops ∈ candidates e key.1 key.2 then some (ops,v) else none

theorem accepted :
    select run e u key = some (ops,v) ↔
      (∃ t, WriterBody.restore e.users key.1 key.2 = some t ∧
        run e.resolve (e.users key.1).account u t = some (ops,v)) ∧
      ops ≠ [] ∧ ∃ input : Inputs n, forget input = e ∧ predict input key.1 key.2 = some ops := by
  rw [← SiteCandidates.range]
  constructor
  · intro ok
    obtain ⟨t,restored,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨xs,z⟩,paid,finish⟩ := Option.bind_eq_some_iff.mp more
    change (if xs ≠ [] ∧ xs ∈ candidates e key.1 key.2 then some (xs,z) else none) = _ at finish
    split at finish
    · cases finish
      exact ⟨⟨t,restored,paid⟩,by assumption⟩
    contradiction
  rintro ⟨⟨t,restored,paid⟩,valid⟩
  simp [select,restored,paid,valid]

theorem restore {t : AssetIntent.Ticket} {users : MultiSigner.Directory}
    {network : CanonicalRequest.Bytes} (ok : AssetIntent.Valid network users AssetSignatures.all t) :
    WriterBody.restore users t.key t.request = some t := by
  have fields : WriterBody.decode users t.key t.request.body = some (WriterBody.input t) := by
    change WriterBody.parse users t.key (t.fields _) (t.fields _) (t.fields _) (t.fields _) = _
    have name := ok.name
    unfold AssetIntent.Ticket.root at name
    simp only [WriterBody.parse,ok.authority,ne_eq,not_true_eq_false,ite_false,ok.address,ok.entry,
      Option.bind_eq_bind,Option.bind_some,ok.resolver,← name,WriterBody.declared _ ok.declared,ok.read]
    rfl
  have entry : BodyCodec.decode t.request.body "entrypoint" = some t.method := ok.entry
  simp only [WriterBody.restore,fields,WriterBody.input,ok.resolver,entry,
    Option.bind_eq_bind,Option.bind_some]
  rfl

theorem step_iff (matchStep : Matches run step enabled) (scope : enabled b.name = true)
    (users : e.users = d.users) (resolve : e.resolve = d.resolve)
    (tag : b.tag = some key) {a : AssetPermit.Approval n} (approved : lookup d b = some a) :
    select run e u key = some (b.ops,v) ↔
      step d u b = some v ∧ b.ops ≠ [] ∧ b.ops ∈ candidates e key.1 key.2 := by
  obtain ⟨k,q,id,_,issued⟩ := PostedHistory.lookup_iff.mp approved
  have same : key = (k,q) := Option.some.inj (tag.symm.trans id)
  subst key
  obtain ⟨_,rfl,rfl⟩ := issued.record
  rw [accepted,← SiteCandidates.range,matchStep d u b v scope]
  simp only [users,resolve,restore issued.valid,approved,Option.some.injEq,exists_eq_left']

def walk (run : Reader n α) (e : Context n) (u : α) : List Ticket → Option (History n × α)
  | [] => some ([],u)
  | k :: rest => do
    let (xs,z) ← select run e u k
    let (tail,v) ← walk run e z rest
    return (xs :: tail,v)

def replay (run : Reader n α) (e : Context n) (u : α) (ks : List Ticket) :=
  if ks.Nodup then walk run e u ks else none

theorem ordered (matchStep : Matches run step enabled)
    (users : e.users = d.users) (resolve : e.resolve = d.resolve)
    (scope : ∀ b ∈ bs, enabled b.name = true)
    (ok : scan (step d) u bs = some v)
    (priced : ∀ b ∈ bs, b.ops ≠ [] ∧ ∃ k : Ticket, b.tag = some k ∧
      b.ops ∈ candidates e k.1 k.2) :
    walk run e u (keys bs) = some (bs.map Batch.ops,v) := by
  induction bs generalizing u with
  | nil => cases ok; rfl
  | cons b bs ih =>
    obtain ⟨z,paid,later⟩ := Option.bind_eq_some_iff.mp ok
    have method := scope b List.mem_cons_self
    obtain ⟨a,approval,_⟩ := (matchStep d u b z method).mp paid
    obtain ⟨yes,k,tag,mem⟩ := priced b List.mem_cons_self
    have hit := (step_iff matchStep method users resolve tag approval).mpr ⟨paid,yes,mem⟩
    have tail := ih (fun y h => scope y (List.mem_cons_of_mem _ h)) later
      (fun y h => priced y (List.mem_cons_of_mem _ h))
    rw [show keys (b :: bs) = k :: keys bs by simp [keys,tag],walk,hit]
    simp only [Option.bind_eq_bind,Option.bind_some,tail,List.map_cons]
    rfl

theorem checked (matchStep : Matches run step enabled)
    (users : env.users = d.users) (resolve : env.resolve = d.resolve)
    (cert : SourceCertificate.Result env s xs)
    (scope : ∀ b ∈ posted s xs, enabled b.name = true)
    (ok : scan (step d) u (posted s xs) = some v) :
    replay run (forget env) u (requests s xs) = some (SiteJournal.payments s xs,v) := by
  rw [replay,ite_eq_left cert.exact.unique]
  apply ordered matchStep users resolve scope ok
  intro b mem
  obtain ⟨k,q,tag,pred,_⟩ := cert.perBatch b mem
  obtain ⟨_,_,_,_,_,rfl,_,active⟩ := EdHistory.occurrence mem
  exact ⟨active,(k,q),tag,SiteCandidates.included pred⟩

end SoraSwap.BranchReplay
