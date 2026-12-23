/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeVaultDirectory
import SoraSwap.VaultPosted

/-! One signed vault call on a shared ledger. Requests occupy a global
index. The stored request chooses the vault on a claim. Check the
conditions that keep all other vaults funded with the actual caller. -/
namespace SoraSwap.VaultBatch
open Vault (Config Event)
open VaultPosted (Manager Route Applied)
open VaultExecution (Call Records)
open VaultJournal (postings)
open CodeVaultDirectory (Directory project routes execute commit Respects Later)
open PostedHistory (Policy Batch lookup batch)
open AssetPermit (Approval)
open AssetIntent (Ticket)

structure Registry (n m v : Nat) where
  address : String
  cfg : Fin v → Config n
  name : Fin v → String
  vaults : ∀ k j, name k = name j → k = j
  request : Fin m → String
  unique : ∀ i j, request i = request j → i = j

structure Notice (n m v : Nat) where
  ticket : Ticket
  height : Nat
  vault : Fin v
  actor : Fin n
  route : Route
  op : Call m
  event : Event n m

variable {n m v : Nat} {c : Registry n m v} {s t : Directory n m v}
    {d : Policy n} {x : MultiSigner.Call n} {b : Batch n} {k : Fin v}
    {a : Fin n} {op : Call m} {r : Notice n m v} {slot : Nat}
    {l : Ledger.State n}

def manager (c : Registry n m v) (k : Fin v) (height : Nat) : Manager n m :=
  ⟨c.address,c.name k,c.cfg k,c.request,c.unique,fun _ => false,fun _ => height⟩

def Ready (c : Registry n m v) (s : Directory n m v) :=
  CodeVaultDirectory.Valid s ∧ ∀ j, VaultRelease.Valid (c.cfg j) (project s j)

def target (c : Registry n m v) (s : Directory n m v) (t : Ticket) (route : Route) : Option (Fin v) := do
  if route = Route.claim then
    let raw ← t.args.lookup "request_id"
    let i ← (List.finRange m).find? fun j => decide (c.request j = raw)
    CodeVaultDirectory.binding s i
  else
    let raw ← t.args.lookup "vault_id"
    (List.finRange v).find? fun j => decide (c.name j = raw)

def allows (src dst : Config n) (a : Fin n) (op : Call m) : Bool :=
  match op with
  | .deposit _ => decide (dst.share ≠ src.share ∧
      (dst.underlying = src.underlying → dst.custody ≠ a))
  | .request .. => decide (dst.share ≠ src.share ∧
      (dst.underlying = src.share → dst.custody ≠ a))
  | .claim _ => decide (dst.underlying = src.underlying → dst.custody ≠ src.custody)

def isolated (c : Registry n m v) (k : Fin v) (a : Fin n) (op : Call m) :=
  (List.finRange v).all fun j => decide (j = k) || allows (c.cfg k) (c.cfg j) a op

theorem respects (ok : isolated c k a op = true) :
    ∀ j, j ≠ k → Respects (c.cfg k) (c.cfg j) a op := by
  intro j ne
  have hit := List.all_eq_true.mp ok j (List.mem_finRange _)
  cases op <;> simp [ne,allows,Respects] at hit ⊢ <;> grind

def one (c : Registry n m v) (s : Directory n m v) (d : Policy n) (b : Batch n)
    (slot : Nat) : Option (Directory n m v × Notice n m v) := do
  let a ← lookup d b
  let route ← VaultPosted.route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let k ← target c s a.ticket route
  let op ← VaultPosted.read (manager c k slot) a.ticket route
  guard (a.ticket.address = c.address ∧ s.slot ≤ slot ∧ isolated c k actor op = true)
  let (e,t) ← execute c.cfg (fun _ _ => true) {s with slot} k actor op
  guard (b.ops = postings (c.cfg k) e)
  return (t,⟨a.ticket,slot,k,actor,route,op,e⟩)

structure Paid (c : Registry n m v) (s t : Directory n m v)
    (d : Policy n) (x : MultiSigner.Call n) (r : Notice n m v) : Prop where
  prior : Ready c s
  after : Ready c t
  assigned : ∃ approval, lookup d (batch x) = some approval ∧ approval.ticket = r.ticket ∧
    Applied d (manager c r.vault r.height) (project s r.vault) x (project t r.vault)
      approval r.route r.actor r.op r.event
  choice : target c s r.ticket r.route = some r.vault
  safe : ∀ j, j ≠ r.vault → Respects (c.cfg r.vault) (c.cfg j) r.actor r.op
  height : s.slot ≤ r.height ∧ t.slot = r.height
  run : execute c.cfg x.inv.auth {s with slot := r.height} r.vault r.actor r.op = some (r.event,t)
  ledger : Ledger.run x.inv.auth s.ledger x.inv.ops = some t.ledger
  exactOps : x.inv.ops = postings (c.cfg r.vault) r.event
  other : ∀ j, j ≠ r.vault → project t j = {project s j with ledger := t.ledger, slot := r.height}
  index : t.index = CodeVaultIndex.update s.index r.event

theorem accepted (ready : Ready c s)
    (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some l)
    (ok : one c s d (batch x) slot = some (t,r)) :
    Paid c s t d x r ∧ t.ledger = l ∧ r.height = slot := by
  simp only [one,bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq,Prod.exists,
    ite_eq_left_iff,show (failure : Option Unit) = none from rfl,
    reduceCtorEq,imp_false,Decidable.not_not,Prod.mk.injEq] at ok
  obtain ⟨approval,look,route,path,actor,who,k,choice,op,read,_,check,e,u,run,_,ops,rfl,rfl⟩ := ok
  have cond : approval.ticket.address = c.address ∧ s.slot ≤ slot ∧
      isolated c k actor op = true := check
  have payments : x.inv.ops = postings (c.cfg k) e := ops
  obtain ⟨allowed,record,v',move,installed⟩ := CodeVaultDirectory.correspondence.mp run
  have pay := ran
  rw [payments] at pay
  obtain ⟨balance,granted⟩ := VaultPosted.reauthorize (c := manager c k slot)
    (VaultExecution.complete record move) pay
  have executed : execute c.cfg x.inv.auth {s with slot} k actor op = some (e,u) :=
    CodeVaultDirectory.correspondence.mpr
      ⟨allowed,record,v',(VaultExecution.sound granted).2,installed⟩
  have closing : u.ledger = l := by rw [installed]; exact balance
  obtain ⟨moved,index,time,frame⟩ := CodeVaultDirectory.effects executed
  obtain ⟨valid,funded⟩ := CodeVaultDirectory.advanced ready.1 ready.2 cond.2.1
  have protectedVaults := respects cond.2.2
  have next := CodeVaultDirectory.accounted funded protectedVaults x.inv.auth
  rw [commit,executed] at next
  have after : Ready c u := ⟨CodeVaultDirectory.preserves valid executed,next⟩
  obtain ⟨_,_,_,root,issued⟩ := PostedHistory.lookup_iff.mp look
  unfold VaultPosted.route at path
  have routeName := List.find?_some path
  have entry : x.inv.entry.name = route.name :=
    (of_decide_eq_true routeName).symm
  have app : Applied d (manager c k slot) (project s k) x (project u k)
      approval route actor op e :=
    ⟨PostedHistory.lookup_iff.mp look,entry,
     VaultPosted.signature issued.valid.declared (root.trans entry),
     by rw [issued.valid.address,cond.1]; rfl,
     by rw [issued.valid.authority]; exact who,
     VaultPosted.fields read,cond.2.1,payments,VaultExecution.complete record moved⟩
  exact ⟨⟨ready,after,⟨approval,look,rfl,app⟩,choice,protectedVaults,⟨cond.2.1,time⟩,
    executed,by rw [closing]; exact ran,payments,frame,index⟩,closing,rfl⟩

theorem Paid.later {u : Directory n m v} (pay : Paid c s t d x r)
    (prior : Later c.cfg u s) : Later c.cfg u t := by
  have next := (prior.advance r.height pay.height.1).call x.inv.auth r.vault r.actor r.op
  rwa [commit,pay.run,Option.map_some,Option.getD_some] at next

theorem Paid.final {u : Directory n m v} {i : Fin m}
    (pay : Paid c s t d x r) (op : r.op = .claim i) (later : Later c.cfg t u)
    (grant : Ledger.Admit n) (j : Fin v) (actor : Fin n) (q : Nat) :
    execute c.cfg grant u j actor (.claim i) = none ∧
    execute c.cfg grant u j actor (.request i q) = none := by
  have paid := pay.run
  rw [op] at paid
  exact CodeVaultDirectory.finality
    (CodeVaultDirectory.advanced pay.prior.1 pay.prior.2 pay.height.1).1 paid later grant j actor q

theorem Paid.approved (pay : Paid c s t d x r) :
    r.ticket.signature = r.route.signature ∧ r.ticket.signature.root = (batch x).name ∧
    r.ticket.fields "contract_address" = some c.address ∧
    (r.ticket.fields "authority").bind d.resolve.account = some r.actor ∧
    VaultPosted.Fields (manager c r.vault r.height) r.ticket r.route r.op := by
  obtain ⟨a,_,eq,app⟩ := pay.assigned
  obtain ⟨_,_,_,root,_⟩ := app.approved
  rw [← eq]
  exact ⟨app.signature,root,app.address,app.authority,app.fields⟩

end SoraSwap.VaultBatch
