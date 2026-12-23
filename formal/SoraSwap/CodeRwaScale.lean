/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaApproval
import SoraSwap.LedgerScale

/-!
Connect the compiled payment list to checked ledger quantities. Every
packet is a transfer. Capacity at the opening supply therefore suffices.
-/
namespace SoraSwap.CodeRwaScale
open CodeRwaSelect (Encoding Accurate unit)
open CodeRwaCommit (execute run)
open CodeRwaBatch (preview)
open CodePolicy (Loaded)
open Ledger (Asset Admit)
open LedgerScale (tick Aligned Safe Budget AtScale checked)
open Redemption (Config State Action)
open RedemptionPosted (payments)

variable {n m : Nat} {x : Loaded} {z : Encoding} {sc : Asset → Nat}
  {s t : State n m} {a : Fin n} {slot : Nat} {op : Action m}
  {c : Config n} {auth : Admit n}

def encoding (safe : Safe sc s.ledger) (c : Config n) : Encoding :=
  ⟨some ⟨sc c.nav,Nat.lt_succ_of_le (safe.digits c.nav)⟩,some s.window⟩

theorem represented (safe : Safe sc s.ledger) (nav : tick sc c.nav = c.tick) :
    Accurate (encoding safe c) c s :=
  ⟨nav,rfl⟩

def Precise (sc : Asset → Nat) (c : Config n) (s : State n m) (a : Fin n) (op : Action m) :=
  ∀ o ∈ payments c s a op, Aligned sc o

theorem budget (safe : Safe sc s.ledger) (aligned : Precise sc c s a op) :
    Budget sc s.ledger (payments c s a op) := by
  refine ⟨aligned,fun coin => ?_⟩
  have limit := safe.capacity coin
  cases op with
  | report | window | request =>
    simpa [payments,LedgerScale.gross,Ledger.issued] using limit
  | cancel i | settle i =>
    cases hit : s.ticket i <;>
      simpa [payments,hit,LedgerScale.gross,Ledger.issued] using limit

theorem same (ok : CodeRwaImage.Checked x) (layout : Accurate z c s)
    (safe : Safe sc s.ledger) (aligned : Precise sc c s a op) :
    run x.file z c (checked sc auth) s a slot op = run x.file z c auth s a slot op := by
  have paid := LedgerScale.same_run safe (budget safe aligned) auth
  unfold run
  cases hit : preview x.file z c s a slot op with
  | none => rfl
  | some p =>
    rw [← CodeRwaBatch.payments ok layout hit] at paid
    simp only [Option.bind_eq_bind,Option.bind_some,CodeRwaDecode.post,paid]

private theorem aligned_ops {l u : Ledger.State n} {ops : List (Ledger.Op n)}
    (safe : Safe sc l) (ran : Ledger.run (checked sc auth) l ops = some u) :
    Safe sc u ∧ ∀ o ∈ ops, Aligned sc o ∧ AtScale (sc o.asset) (LedgerScale.amount o.action) := by
  induction ops generalizing l with
  | nil =>
    cases ran
    exact ⟨safe,by simp⟩
  | cons o ops ih =>
    obtain ⟨v,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,fit,next⟩ := (LedgerScale.checked_step safe).mp first
    obtain ⟨last,all⟩ := ih next rest
    refine ⟨last,fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨((LedgerScale.atScale_iff (safe.digits _)).mp fit).1,fit⟩
    exact all _ later

theorem admission (ok : CodeRwaImage.Checked x) (plain : CodeRwaSelect.Plain op) (layout : Accurate z c s)
    (safe : Safe sc s.ledger) :
    execute x.file z c (checked sc auth) s a slot op = some t ↔
    execute x.file z c auth s a slot op = some t ∧ Precise sc c s a op ∧ Safe sc t.ledger := by
  constructor
  · intro paid
    obtain ⟨p,_,ops,ran,_⟩ := CodeRwaCommit.applied ok plain layout paid
    obtain ⟨last,all⟩ := aligned_ops safe ran
    have aligned : Precise sc c s a op := by
      rw [Precise,← ops]
      exact fun o mem => (all o mem).1
    rw [execute,same ok layout safe aligned] at paid
    exact ⟨paid,aligned,last⟩
  · rintro ⟨paid,aligned,_⟩
    rw [execute,same ok layout safe aligned]
    exact paid

theorem exact_admission (ok : CodeRwaImage.Checked x) (plain : CodeRwaSelect.Plain op) (layout : Accurate z c s)
    (safe : Safe sc s.ledger) :
    execute x.file z c (checked sc auth) s a slot op = some t ↔
    execute x.file z c auth s a slot op = some t ∧ Precise sc c s a op := by
  constructor
  · intro paid
    obtain ⟨ran,aligned,_⟩ := (admission ok plain layout safe).mp paid
    exact ⟨ran,aligned⟩
  · rintro ⟨paid,aligned⟩
    rw [execute,same ok layout safe aligned]
    exact paid

theorem approved {policy : PostedHistory.Policy n} {manager : RedemptionPosted.Manager n m}
    {before after : RedemptionPosted.State n m} {call : MultiSigner.Call n}
    {approval : AssetPermit.Approval n} {route : RedemptionPosted.Route}
    (ok : CodeRwaImage.Checked x)
    (app : RedemptionPosted.Applied policy manager before call after approval route a op)
    (plain : CodeRwaSelect.Plain op) (safe : Safe sc before.book.ledger)
    (nav : tick sc manager.config.nav = manager.config.tick) :
    let z := encoding safe manager.config
    (execute x.file z manager.config (checked sc call.inv.auth) before.book a after.slot op =
      some after.book ↔ ∀ o ∈ call.inv.ops, Aligned sc o) ∧
    (∃ p, preview x.file z manager.config before.book a after.slot op = some p ∧
      p.ops = call.inv.ops) := by
  have layout := represented safe nav
  refine ⟨?_,(CodeRwaApproval.reproduced ok app plain layout).2⟩
  rw [exact_admission ok plain layout safe,CodeRwaCommit.posted ok plain layout,app.executed,
    Precise,app.payment]
  simp

theorem request {i : Fin m} {q : Nat} (ok : CodeRwaImage.Checked x)
    (layout : Accurate z c s) (safe : Safe sc s.ledger) (nav : tick sc c.nav = c.tick)
    (paid : execute x.file z c (checked sc auth) s a slot (.request i q 0) = some t) :
    tick sc c.share ∣ q ∧ ∃ r, t.ticket i = some r ∧
      tick sc c.nav ∣ r.payout ∧ tick sc c.share ∣ r.shares := by
  obtain ⟨posted,precise,_⟩ := (admission (op := .request i q 0) ok rfl layout safe).mp paid
  have shares : tick sc c.share ∣ q := precise _ (List.mem_singleton_self _)
  rw [CodeRwaCommit.posted (op := .request i q 0) ok rfl layout] at posted
  obtain ⟨_,_,_,_,_,row,_⟩ := Redemption.lock posted
  refine ⟨shares,_,row,?_,shares⟩
  change tick sc c.nav ∣ Redemption.Projection.quote c q s.price
  rw [← CodeRwaSelect.exact_quote layout,nav,← layout.1]
  exact (CodeRwaSelect.floor z q s.price).2.2

theorem close {i : Fin m} {r : Redemption.Ticket n}
    (row : s.ticket i = some r) (share : tick sc c.share ∣ r.shares)
    (nav : tick sc c.nav ∣ r.payout) :
    Precise sc c s a (.settle i) ∧ Precise sc c s a (.cancel i) := by
  simp [Precise,payments,row,Aligned,LedgerScale.amount,nav,share]

end SoraSwap.CodeRwaScale
