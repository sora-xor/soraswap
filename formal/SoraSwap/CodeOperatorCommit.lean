/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorRuntime

/-! The request lookup can fail even though its method never transfers
an asset. The host permission for that method is still AssetOps. -/
namespace SoraSwap.CodeOperatorCommit
open OperatorExecution (State Service Terms Context Task Call Flow Result Role Plan)
open OperatorExecution.Projection (move role perform silent put prepare)
open CodeOperatorSelect (Frame Registry input tick base active select definition)
open CodeOperatorDecode (expected)
open CodeOperatorPlan (plan ready distinct effect amount measurement)
open CodeOperatorRuntime (preview planned)
open CodeOperatorExecution (Proposal Change dry maximum)
open CodePolicy (Loaded)

variable {n m : Nat}

def proposal (file : CodeImage.File) (assets : Registry) (ctx : Context n)
    (s : State n m) (call : Call n m) :=
  if ctx.granted (role call) then preview file (input assets ctx s call) else none

def save (s : State n m) (call : Call n m) (p : Proposal n) (l : Ledger.State n) :
    Option (Result n m) :=
  match call,p.change with
  | .register i _,.register r => some ⟨{s with ledger := l,book := put s i r},silent⟩
  | .setDelay _,.delay slots => some ⟨{s with ledger := l,delay := some slots},silent⟩
  | .act i _,.act r e => some ⟨{s with ledger := l,book := put s i r},⟨some (i,e),p.flow⟩⟩
  | _,_ => none

def post (ctx : Context n) (s : State n m) (call : Call n m) (p : Proposal n) :=
  (move ctx.auth s.ledger p.flow).bind (save s call p)

def execute (file : CodeImage.File) (assets : Registry) (ctx : Context n)
    (s : State n m) (call : Call n m) :=
  (proposal file assets ctx s call).bind (post ctx s call)

def commit (file : CodeImage.File) (assets : Registry) (ctx : Context n)
    (s : State n m) (call : Call n m) :=
  (execute file assets ctx s call).getD ⟨s,silent⟩

def Compatible (assets : Registry) (sc : Ledger.Asset → Nat) (s : State n m) : Call n m → Prop
  | .act i (.request _) => ∀ r, s.book i = some r →
    ∃ digits, assets r.terms.bond = some digits ∧ sc r.terms.bond = tick digits
  | _ => True

def Complete (assets : Registry) (sc : Ledger.Asset → Nat) :=
  ∀ a, ∃ digits, assets a = some digits ∧ sc a = tick digits

variable {x : Loaded} {assets : Registry} {sc : Ledger.Asset → Nat} {s : State n m}
  {ctx : Context n} {call : Call n m} {p : Proposal n} {out : Result n m}

theorem compatible (all : Complete assets sc) :
    Compatible assets sc s call := by
  unfold Compatible
  split
  · intro r _; exact all r.terms.bond
  · trivial

theorem permission :
    role call = match (input assets ctx s call).method with
    | .register | .delay => Role.admin
    | .heartbeat => Role.entry
    | _ => Role.assetOps := by
  cases call with
  | register | setDelay => rfl
  | act i task => cases task <;> rfl

theorem registration (ctx : Context n) (d : Option Nat) (r : Option (Service n)) (t : Terms n) :
    dry {base ctx d r .register with terms := t} =
      if r.isNone ∧ t.minimum > 0 then
        some ⟨.register ⟨t,Staking.Operator.initial,0⟩,.none,none,some maximum⟩
      else none := by
  cases r <;> by_cases zero : t.minimum = 0 <;>
    simp [dry,select,base,CodeOperatorSelect.registration,expected,Nat.pos_iff_ne_zero,zero] <;> rfl

theorem delay (ctx : Context n) (d : Option Nat) (slots : Int) :
    dry {base ctx d none .delay with slot := slots} =
      if slots ≥ 1 ∧ slots ≤ 1000000 then some ⟨.delay slots.toNat,.none,none,none⟩ else none := by
  simp only [dry,select,base,CodeOperatorSelect.delay]
  repeat' split
  all_goals first | rfl | omega

theorem missing {i : Fin m} {r : Service n} {q : Nat} (stored : s.book i = some r)
    (absent : assets r.terms.bond = none) (ok : CodeOperatorImage.Checked x) :
    proposal x.file assets ctx s (.act i (.request q)) = none := by
  rw [proposal,planned ok]
  split
  · simp only [input,definition,stored,Option.bind_some,absent]
    apply Eq.trans (CodeOperatorPlan.request (fun _ => tick none) ctx s.delay r false none q rfl)
    cases prepare (fun _ => tick none) s.delay ctx r (.request q) <;> simp [plan,ready, *]
  · rfl

theorem selected {i : Fin m} {task : Task}
    (agree : Compatible assets sc s (.act i task)) :
    dry (input assets ctx s (.act i task)) =
      (s.book i).bind fun r => plan sc ctx s.delay r true task := by
  simp only [input]
  cases h : s.book i with
  | none => exact CodeOperatorPlan.absent ..
  | some r =>
    cases task with
    | bond q => exact CodeOperatorPlan.bond ..
    | accrue q => exact CodeOperatorPlan.accrue ..
    | withdraw => exact CodeOperatorPlan.withdraw ..
    | claim => exact CodeOperatorPlan.claim ..
    | heartbeat => exact CodeOperatorPlan.heartbeat ..
    | request q =>
      obtain ⟨digits,seen,unit⟩ := agree r h
      simp only [definition,Option.bind_some,seen,Option.isSome_some,Option.join_some]
      exact CodeOperatorPlan.request sc ctx s.delay r true digits q unit

def expectedProposal (sc : Ledger.Asset → Nat) (ctx : Context n) (s : State n m) :
    Call n m → Option (Proposal n)
  | .register i t =>
    if (s.book i).isNone ∧ t.minimum > 0 then
      some ⟨.register ⟨t,Staking.Operator.initial,0⟩,.none,none,some maximum⟩
    else none
  | .setDelay slots =>
    if slots ≥ 1 ∧ slots ≤ 1000000 then some ⟨.delay slots,.none,none,none⟩ else none
  | .act i task => (s.book i).bind fun r => plan sc ctx s.delay r true task

theorem proposed (ok : CodeOperatorImage.Checked x) (agree : Compatible assets sc s call) :
    proposal x.file assets ctx s call =
      if ctx.granted (role call) then expectedProposal sc ctx s call else none := by
  rw [proposal,planned ok]
  split
  · cases call with
    | register i t => exact registration ctx s.delay (s.book i) t
    | setDelay slots => simp [input,delay,expectedProposal]; split <;> split <;> first | rfl | omega
    | act => exact selected agree
  · rfl

theorem impossible {l : Ledger.State n} {flow : Flow n} (h : distinct flow = false) :
    move ctx.auth l flow = none := by
  cases flow <;> simp [distinct] at h <;> simp [move,h]

theorem performPlan (sc : Ledger.Asset → Nat) (ctx : Context n) (s : State n m) (call : Call n m) :
    (expectedProposal sc ctx s call).bind (post ctx s call) = perform sc ctx s call := by
  cases call with
  | register => simp only [expectedProposal,perform]; split <;> rfl
  | setDelay => simp only [expectedProposal,perform]; split <;> rfl
  | act i task =>
    simp only [expectedProposal,perform]
    cases s.book i with
    | none => rfl
    | some r =>
      have yes : ready true task = true := by cases task <;> rfl
      simp only [plan,Option.bind_some,yes,Bool.true_and]
      cases h : prepare sc s.delay ctx r task with
      | none => rfl
      | some q =>
        cases diff : distinct q.flow with
        | false => simp [diff,impossible diff]
        | true =>
          simp only [Option.bind_eq_bind,Option.bind_some,diff,ite_true,post,effect]
          cases move ctx.auth s.ledger q.flow <;> rfl

theorem posted (ok : CodeOperatorImage.Checked x) (agree : Compatible assets sc s call) :
    execute x.file assets ctx s call = OperatorExecution.Projection.execute sc ctx s call := by
  rw [execute,proposed ok agree,OperatorExecution.Projection.execute]
  split
  · exact performPlan ..
  · rfl

theorem rejected (failed : proposal x.file assets ctx s call = none ∨
    ∃ q, proposal x.file assets ctx s call = some q ∧ move ctx.auth s.ledger q.flow = none) :
    execute x.file assets ctx s call = none ∧ commit x.file assets ctx s call = ⟨s,silent⟩ := by
  rcases failed with failed | ⟨q,seen,failed⟩ <;> simp [execute,commit,post, *]

def reading : Call n m → Option Int
  | .register .. => some maximum
  | .setDelay _ => none
  | .act _ task => measurement task

theorem outputs (ok : CodeOperatorImage.Checked x) (agree : Compatible assets sc s call)
    (seen : proposal x.file assets ctx s call = some p) :
    p.amount = amount p.flow ∧ p.health = reading call := by
  rw [proposed ok agree] at seen
  split at seen <;> try contradiction
  cases call with
  | register | setDelay =>
    simp only [expectedProposal] at seen
    split at seen <;> cases seen
    exact ⟨rfl,rfl⟩
  | act i task =>
    obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨q,_,e⟩ := Option.bind_eq_some_iff.mp h
    split at e <;> cases e
    exact ⟨rfl,rfl⟩

theorem applied (ok : CodeOperatorImage.Checked x) (agree : Compatible assets sc s call)
    (hit : execute x.file assets ctx s call = some out) :
    ctx.granted (role call) ∧ ∃ q,
      preview x.file (input assets ctx s call) = some q ∧
      proposal x.file assets ctx s call = some q ∧
      q.flow = out.receipt.flow ∧ q.amount = amount out.receipt.flow ∧ q.health = reading call ∧
      move ctx.auth s.ledger q.flow = some out.state.ledger ∧
      save s call q out.state.ledger = some out := by
  obtain ⟨q,seen,done⟩ := Option.bind_eq_some_iff.mp hit
  have grant := seen
  simp [proposal] at grant
  obtain ⟨amt,health⟩ := outputs ok agree seen
  obtain ⟨l,moved,saved⟩ := Option.bind_eq_some_iff.mp done
  have flow : q.flow = out.receipt.flow ∧ l = out.state.ledger := by
    rw [proposed ok agree] at seen
    split at seen <;> try contradiction
    cases call with
    | register | setDelay =>
      simp only [expectedProposal] at seen
      split at seen <;> cases seen
      cases saved
      exact ⟨rfl,rfl⟩
    | act =>
      obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp seen
      obtain ⟨z,_,e⟩ := Option.bind_eq_some_iff.mp h
      split at e <;> cases e
      cases saved
      exact ⟨rfl,rfl⟩
  rw [flow.2] at moved saved
  exact ⟨grant.1,q,grant.2,seen,flow.1,amt.trans (congrArg amount flow.1),health,moved,saved⟩

end SoraSwap.CodeOperatorCommit
