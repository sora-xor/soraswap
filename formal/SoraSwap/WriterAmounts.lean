/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterReceipt

/-!
Relate each journal receipt to the checked source path. The amount cases
follow the inventory of 168 source sites. A direct amount is recovered
from the submitted bytes. Quote and state computations still depend on
their individual input evidence.
-/
namespace SoraSwap.WriterAmounts
open MultiSigner (Row Step Call journal)
open SignerTimeline (Population)
open Ledger (State Op)
open PostedHistory (Policy)
open WriterAudit (permits)
open WriterReceipt (Receipt)
open AssetPermit (Approval)
open AssetPath (Rule Site)
open AssetBinding (Binding)
open AssetIntent (Ticket)
open CanonicalRequest (Accepted)
open AmountCoverage (source)
open AssetOperands (fields Link)
open AssetSignatures (all)

structure Model (n : Nat) where
  entries : List AssetAccess.Entry
  table : List Rule
  functions : List AssetBinding.Function
  word : Ticket → List Site
  pool : Ticket → SwapIntent.Venue n
  hub : Ticket → N3xIntent.Snapshot n

structure Review {n : Nat} (d : Policy n) (m : Model n) : Prop where
  abi : AssetABI.Complete m.entries all
  bindings : AssetBinding.Complete m.table all m.functions
  inventory : AmountBindingCoverage.Checked m.table all m.functions
  aligned : d.approvals.all
    (AssetAlignment.review d.network d.users all d.resolve m.table m.functions m.word) = true
  swaps : d.approvals.all (SwapIntent.review d.network d.users all d.resolve m.pool) = true
  hubs : d.approvals.all (N3xIntent.review d.network d.users all d.resolve m.hub) = true

variable {n : Nat} {p : Population} {d : Policy n} {m : Model n} {s u v t : State n}
  {xs l r : List (Step p n)} {x : Call n} {left right : List (Op n)} {a : Approval n}
  {before after : List (Row n)} {row : Row n} {req : Accepted} {b : Binding}
  {op : Op n} {i : Nat} {vs : AssetValues.Values} {site : Site} {line : AssetInstruction.Instruction n}

def quantity (users : MultiSigner.Directory) (k : Nat) (req : Accepted) (key : String) : Option Nat := do
  let input ← WriterBody.decode users k req.val.body
  (input.args.lookup key).bind AssetNumber.quantity

def Product (d : Policy n) (m : Model n) (a : Approval n) (b : Binding) (ops : List (Op n))
    (i : Nat) (op : Op n) : Prop :=
  let q := LedgerScale.amount op.action
  (∃ f r, AmountRead.select b = some (f,r) ∧ 0 < q ∧ AmountRead.Evidence d.resolve a.ticket f r i q) ∨
  (∃ f r, AmountFormula.select b = some (f,r) ∧ 0 < q ∧
    AmountFormula.compute (AmountFormula.inputs d.resolve a.ticket i op.asset) r = some q) ∨
  (∃ f r, AmountLocal.select b = some (f,r) ∧ 0 < q ∧
    AmountLocal.compute (AmountFormula.inputs d.resolve a.ticket i op.asset) r = some q) ∨
  (AmountBindingCoverage.route b ≠ none ∧ a.ticket.signature.root = AmountRoute.root ∧
    AmountRoute.Cycles (AmountRoute.labels m.functions (m.word a.ticket)) ops)

def Explained (d : Policy n) (m : Model n) (a : Approval n) (req : Accepted) (b : Binding)
    (ops : List (Op n)) (i : Nat) (op : Op n) : Prop :=
  match source a.ticket.signature b with
  | .register => op.action = .registerOnce
  | .signed =>
    let q := LedgerScale.amount op.action
    ∃ key, Link a.ticket.signature b "amount" key ∧
      a.ticket.args.lookup key = some (AssetNumber.magnitude q) ∧
      quantity d.users a.ticket.key req key = some q
  | .swap => ∃ route q, a.ticket.signature.root = route.name ∧
      SwapIntent.Priced (m.pool a.ticket) route d.users d.resolve a.ticket q ∧
      SwapIntent.instructions (m.pool a.ticket) route q = ops
  | .hub => ∃ route input plan, a.ticket.signature.root = route.name ∧
      N3xIntent.Priced (m.hub a.ticket) route d.users d.resolve a.ticket input plan ∧ plan.ops = ops
  | .product => Product d m a b ops i op

private theorem direct {ρ : AssetInstruction.Resolution n} {t : Ticket} {users : MultiSigner.Directory}
    (matched : AssetOperands.Matched ρ t b op)
    (read : WriterBody.decode users t.key req.val.body = some (WriterBody.input t))
    (link : ∃ k, Link t.signature b "amount" k)
    (amount : ("amount",AssetOperands.Operand.quantity (LedgerScale.amount op.action)) ∈ fields op) :
    let q := LedgerScale.amount op.action
    ∃ key, Link t.signature b "amount" key ∧ t.args.lookup key = some (AssetNumber.magnitude q) ∧
      quantity users t.key req key = some q := by
  obtain ⟨key,path⟩ := link
  obtain ⟨_,text,hit,parse,canonical⟩ := matched.parameters _ _ amount key path
  refine ⟨key,path,by rw [hit,canonical],?_⟩
  simp only [quantity,read,WriterBody.input,Option.bind_eq_bind,Option.bind_some,hit,parse]

theorem explain (review : Review d m)
    (receipt : Receipt d s xs before row after l x r left right u v t a req)
    (checked : ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
      d.approvals a.ticket.key req.val a vs x.inv.ops)
    (atLine : ApprovalSites.Line m.functions m.word d.resolve (d.users a.ticket.key).account a vs
      left.length line site b row.op) :
    Explained d m a req b x.inv.ops left.length row.op := by
  have matched := atLine.source.matched
  have spec := AmountCoverage.source_spec a.ticket.signature b
  by_cases reg : b.write.kind = .register
  · rw [Explained,spec.1.mpr reg]
    rw [matched.kind] at reg
    cases act : row.op.action <;> rw [act] at reg <;> first | rfl | contradiction
  have slot := spec.2 "amount" (AmountCoverage.quantity_iff.mpr ⟨rfl,reg⟩)
  unfold Explained
  cases kind : source a.ticket.signature b with
  | register => exact False.elim (reg (spec.1.mp kind))
  | signed =>
    apply direct matched receipt.decoded (slot.1.mp kind)
    rw [matched.kind] at reg
    unfold fields
    cases act : row.op.action <;> rw [act] at reg <;> first | contradiction | simp [LedgerScale.amount]
  | swap =>
    obtain ⟨route,found⟩ := Option.isSome_iff_exists.mp (slot.2.1.mp kind).2
    have hit := List.find?_some found
    have name : a.ticket.signature.root = route.name := (of_decide_eq_true hit).symm
    obtain ⟨q,price,paid⟩ := SwapIntent.checked review.swaps checked.issued name
    exact ⟨route,q,name,SwapIntent.priced price,paid⟩
  | hub =>
    obtain ⟨route,found⟩ := Option.isSome_iff_exists.mp (slot.2.2.1.mp kind).2.2
    have hit := List.find?_some found
    have name : a.ticket.signature.root = route.name := (of_decide_eq_true hit).symm
    obtain ⟨input,plan,price,paid⟩ := N3xIntent.checked review.hubs checked.issued name
    exact ⟨route,input,plan,name,price,paid⟩
  | product => exact AmountBindingCoverage.enforced review.abi review.inventory checked atLine kind

def Explains (d : Policy n) (m : Model n) (s : State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) : Prop :=
    ∃ l x r left right u v t a req vs line site b,
      Receipt d s xs before row after l x r left right u v t a req ∧
      ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
        d.approvals a.ticket.key req.val a vs x.inv.ops ∧
      ApprovalSites.Line m.functions m.word d.resolve (d.users a.ticket.key).account a vs
        left.length line site b row.op ∧
      b.root = row.entry.name ∧ Explained d m a req b x.inv.ops left.length row.op

theorem atRow (review : Review d m)
    (ok : EffectAudit.accept d.users s xs (permits d) = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (split : journal s xs = before ++ row :: after) :
    Explains d m s xs before row after := by
  obtain ⟨l,x,r,left,right,u,v,t,a,req,receipt⟩ := WriterReceipt.atRow ok codec split
  obtain ⟨k,request,tag,_,issued⟩ := receipt.approved
  simp only [PostedHistory.batch,receipt.tag,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tag
  obtain ⟨rfl,rfl⟩ := tag
  obtain ⟨vs,rep⟩ := ApprovalSites.checked review.abi review.bindings review.aligned issued
  obtain ⟨line,site,b,seen⟩ := rep.sites left row.op right receipt.inside
  exact ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,receipt,rep,seen,
    seen.root.trans receipt.name,explain review receipt rep seen⟩

/-- The repository checker specializes this proposition to the current
    public entry list, path table and Kotodama function bindings. -/
def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : Ticket → List Site)
    (pool : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (s : State n) (xs : List (Step p n)),
    d.approvals.all (AssetAlignment.review d.network d.users all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users all d.resolve hub) = true →
    EffectAudit.accept d.users s xs (permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ before row after, journal s xs = before ++ row :: after →
      Explains d ⟨entries,table,fs,word,pool,hub⟩ s xs before row after

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (abi : AssetABI.Complete entries all)
    (bindings : AssetBinding.Complete table all fs)
    (inventory : AmountBindingCoverage.Checked table all fs) :
    Checked entries table fs := by
  intro n p d word pool hub s xs aligned swaps hubs ok codec before row after split
  exact atRow ⟨abi,bindings,inventory,aligned,swaps,hubs⟩ ok codec split

end SoraSwap.WriterAmounts
