/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceWrite
import SoraSwap.TwammPosted

/-!
Predict a whole ordered batch from the request and independent evidence.
The ticket is recovered from the signed bytes. Only the proof of agreement
uses an approval or the actual journal. A static path still needs a witness
of which branches ran and of any state and host reads along that path.
-/
namespace SoraSwap.SourceBatch
open Ledger (Op)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetSignatures (all)
open AssetPath (Site)
open PostedHistory (Policy)
open WriterAmounts (Model Review)
open CanonicalRequest (Bytes Request)
open AssetPermit (Issued Approval)

structure Tick (n : Nat) where
  manager : TwammIndexed.Manager n
  state : TwammIndexed.State manager

structure Inputs (n : Nat) where
  network : Bytes
  users : MultiSigner.Directory
  resolve : Resolution n
  model : Model n
  tick : Ticket → Option (Tick n)

variable {n : Nat} {m : Model n} {d : Policy n} {ops : List (Op n)}
  {k : Nat} {req : Request} {a : Approval n} {t : Ticket}
  {ticks : Ticket → Option (Tick n)} {vs : AssetValues.Values}

def line (m : Model n) (ρ : Resolution n) (t : Ticket) (i : Nat) (s : Site) :=
  (AssetBinding.bind m.functions s).bind (SourceWrite.emit ρ t i)

def build (m : Model n) (ρ : Resolution n) (t : Ticket) : Nat → List Site → Option (List (Op n))
  | _, [] => some []
  | i, s :: ss => do
    let op ← line m ρ t i s
    let rest ← build m ρ t (i + 1) ss
    return op :: rest

def tickPlan (ticks : Ticket → Option (Tick n)) (t : Ticket) : Option (List (Op n)) := do
  let x ← ticks t
  let c := x.manager
  if t.address = c.address ∧ c.assetOps t = true ∧ x.state.slot ≤ c.now t then
    match TwammIndexed.prepare x.state (c.now t) with
    | .ready p => some p.ops
    | .stopped _ => none
  else none

def quote (m : Model n) (users : MultiSigner.Directory) (ρ : Resolution n)
    (ticks : Ticket → Option (Tick n)) (t : Ticket) : Option (List (Op n)) :=
  if t.signature.root = AmountRoute.root then tickPlan ticks t
  else
    match SwapIntent.route t.signature.root with
    | some r => (SwapIntent.price (m.pool t) r users ρ t).map (SwapIntent.instructions (m.pool t) r)
    | none =>
      match N3xIntent.route t.signature.root with
      | some r => (N3xIntent.price (m.hub t) r users ρ t).map fun p => p.2.ops
      | none => build m ρ t 0 (m.word t)

def path (m : Model n) (t : Ticket) :=
  m.table.any fun r => decide (r.entry.name = t.signature.root) &&
    AssetPath.accepts id r.entry.name r.body (m.word t)

def predict (env : Inputs n) (k : Nat) (req : Request) : Option (List (Op n)) := do
  let t ← WriterBody.restore env.users k req
  if t.check env.network env.users all && path env.model t then
    let ops ← quote env.model env.users env.resolve env.tick t
    if AssetAlignment.align env.model.functions env.resolve t (env.model.word t) ops then
      return ops
    else none
  else none

theorem build_eq {ss : List Site} {i : Nat} {ρ : Resolution n}
    (len : ss.length = ops.length)
    (one : ∀ front op back, ops = front ++ op :: back →
      ∃ s, ss[front.length]? = some s ∧ line m ρ t (i + front.length) s = some op) :
    build m ρ t i ss = some ops := by
  induction ops generalizing ss i with
  | nil =>
    have : ss = [] := List.eq_nil_of_length_eq_zero len
    rw [this]; rfl
  | cons op rest ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨y,here,emit⟩ := one [] op rest rfl
      change some s = some y at here
      cases here
      have tail : build m ρ t (i+1) ss = some rest := by
        apply ih (Nat.succ.inj len)
        intro front o back split
        obtain ⟨z,found,ok⟩ := one (op :: front) o back (by rw [split]; rfl)
        exact ⟨z,found,by rw [show i+1+front.length = i+(op :: front).length by simp; omega]; exact ok⟩
      change line m ρ t i s = some op at emit
      simp only [build,emit,tail,Option.bind_eq_bind,Option.bind_some]; rfl

theorem ordinary (review : Review d m)
    (checked : ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
      d.approvals k req a vs ops)
    (simple : SourceWrite.Ordinary a.ticket) :
    build m d.resolve a.ticket 0 (m.word a.ticket) = some ops := by
  apply build_eq checked.length
  intro front op back split
  obtain ⟨_,site,b,atLine⟩ := checked.sites front op back split
  refine ⟨site,atLine.position,?_⟩
  rw [Nat.zero_add,line,atLine.binding]
  exact SourceWrite.reconstruct review checked atLine simple

theorem quoted (review : Review d m)
    (issued : Issued d.network d.users all d.resolve d.approvals k req ops a)
    (hook : a.ticket.signature.root = AmountRoute.root → tickPlan ticks a.ticket = some ops) :
    quote m d.users d.resolve ticks a.ticket = some ops := by
  unfold quote
  split
  · exact hook (by assumption)
  rename_i away
  cases swap : SwapIntent.route a.ticket.signature.root with
  | some r =>
    have hit := List.find?_some swap
    obtain ⟨q,price,paid⟩ := SwapIntent.checked review.swaps issued
      (r := r) (of_decide_eq_true hit).symm
    simp only [price,Option.map_some,paid]
  | none =>
    cases hub : N3xIntent.route a.ticket.signature.root with
    | some r =>
      dsimp only
      have pass := List.all_eq_true.mp review.hubs a issued.record.1
      have compiled := AssetPermit.compile_iff.mpr ⟨issued.valid,issued.issued⟩
      simp only [N3xIntent.review,hub,compiled] at pass
      cases val : N3xIntent.price (m.hub a.ticket) r d.users d.resolve a.ticket with
      | none => simp [val] at pass
      | some pair =>
        obtain ⟨i,p⟩ := pair
        have paid : p.ops = ops := by simpa [val] using pass
        exact congrArg some paid
    | none =>
      obtain ⟨vs,checked⟩ := ApprovalSites.checked review.abi review.bindings review.aligned issued
      exact ordinary review checked ⟨away,swap,hub⟩

theorem exact (review : Review d m)
    (issued : Issued d.network d.users all d.resolve d.approvals k req ops a)
    (restored : WriterBody.restore d.users k req = some a.ticket)
    (hook : a.ticket.signature.root = AmountRoute.root → tickPlan ticks a.ticket = some ops) :
    predict ⟨d.network,d.users,d.resolve,m,ticks⟩ k req = some ops := by
  obtain ⟨⟨rule,member,name,runs⟩,align⟩ := AssetAlignment.checked review.aligned issued
  have hit : path m a.ticket = true :=
    List.any_eq_true.mpr ⟨rule,member,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true name,(AssetPath.exact_sites ..).mpr runs⟩⟩
  simp only [predict,restored,AssetIntent.check_iff.mpr issued.valid,hit,quoted review issued hook,
    Bool.true_and,align,ite_true,Option.bind_eq_bind,Option.bind_some]
  rfl

end SoraSwap.SourceBatch
