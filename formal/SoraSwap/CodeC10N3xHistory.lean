/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xDelivery
import SoraSwap.CodeC10N3xLocality

/-!
Replay each deposit and redemption from the caller's starting image.
A fee claim or tolerance change still uses the source-level caller. The
host obligations refer only to the state reached after the prior calls.
-/
namespace SoraSwap.CodeC10N3xHistory
open N3xExecution.Projection
open N3xExecution (Invariant)
open CodeC10N3xJournal (Attempt Snapshot Result applyCall update permitted Reconciled authorized)
open CodeC10N3xChecks (Certified)
open CodeC10N3xRuntime (Host)
open CodeC10N3xSettlement (Runtime settle)
open CodeC10Memory (Word Image)
open CodeC10N3xDisclosure (Pair packet History combine approve Safe)
open CodeC10N3xLocality (Visible Opening Parallel SameOutcome)
open CodeC10Policy (Loaded)
open CodeC10Image (File)
open CodePublicFrame (Names)
open CodeQuoteEval (Scales)
open CodeC10Privacy (stream)
open CodeQuotePlan (Request)

structure Call (n : Nat) where
  attempt : Attempt n
  host : Host
  origin : Word
  decode : Word → Option Nat
  first : Image

variable {n : Nat} {x : Loaded} {f : File} {c : Config n} {sc : Nat → Option Nat}
  {s t : Snapshot n} {a : Call n} {xs ys : List (Call n)}

def trade (a : Call n) (r : Request) : CodeC10N3xPlan.Attempt n :=
  ⟨a.attempt.ctx,r,a.attempt.scratch,a.attempt.depth⟩

def request : Input n → Option Request
  | .deposit u v w => some (.deposit u v w)
  | .burn q => some (.burn q)
  | _ => none

def apply (f : File) (c : Config n) (s : Snapshot n) (a : Call n) :=
  match request a.attempt.input with
  | none => execute c a.attempt.ctx s.book s.ledger a.attempt.input
  | some r => settle a.host f c s.book s.ledger (trade a r) a.origin a.decode a.first

def Valid (f : File) (c : Config n) (sc : Nat → Option Nat) (s : Snapshot n) (a : Call n) :=
  ∀ r, request a.attempt.input = some r → a.attempt.ctx.assetOps →
    a.attempt.ctx.actor ≠ c.hub.vault →
    ∃ b, Runtime a.host f c s.book sc (trade a r) b a.origin a.decode a.first

theorem requestInput {i : Input n} {r : Request} (hit : request i = some r) : r.input = i := by
  cases i <;> simp [request] at hit <;> subst r <;> rfl

theorem agrees (ok : Certified x) (precision : Scales c sc) (valid : Valid x.file c sc s a) :
    apply x.file c s a = applyCall x.file c sc s a.attempt := by
  rw [apply,applyCall,CodeC10N3xBatch.agrees ok.ready precision]
  split
  · rfl
  rename_i r hit
  have input := requestInput hit
  by_cases pass : a.attempt.ctx.assetOps ∧ a.attempt.ctx.actor ≠ c.hub.vault
  · obtain ⟨b,env⟩ := valid r hit pass.1 pass.2
    rw [CodeC10N3xSettlement.execution ok precision env,← input]
    rfl
  · rw [← input]
    change _ = execute c (trade a r).ctx s.book s.ledger (trade a r).request.input
    rw [← CodeC10N3xPlan.execution (a := trade a r) ok.ready.prices.bodies precision]
    simp [settle,CodeC10N3xPlan.applyPlan,CodeC10N3xPlan.plan,trade,guard,pass]

def run (f : File) (c : Config n) : Snapshot n → List (Call n) → Result n
  | s,[] => ⟨s,[],[]⟩
  | s,a :: rest =>
    match apply f c s a with
    | none =>
      let out := run f c s rest
      {out with accepted := false :: out.accepted}
    | some (p,m) =>
      let out := run f c (update s a.attempt p m) rest
      ⟨out.final,p.ops ++ out.ops,true :: out.accepted⟩

def Ready (f : File) (c : Config n) (sc : Nat → Option Nat) :
    Snapshot n → List (Call n) → Prop
  | _,[] => True
  | s,a :: rest => Valid f c sc s a ∧
    match apply f c s a with
    | none => Ready f c sc s rest
    | some (p,m) => Ready f c sc (update s a.attempt p m) rest

theorem journal (ok : Certified x) (precision : Scales c sc) (ready : Ready x.file c sc s xs) :
    run x.file c s xs = CodeC10N3xJournal.run x.file c sc s (xs.map Call.attempt) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [Ready] at ready
    rw [run,List.map_cons,CodeC10N3xJournal.run,← agrees ok precision ready.1]
    have later := ready.2
    cases hit : apply x.file c s a <;> rw [hit] at later
    · rw [ih later]
    · rename_i pair
      obtain ⟨p,m⟩ := pair
      dsimp only
      rw [ih later]

theorem locality {v : LedgerLocality.View n} {sc' : Nat → Option Nat}
    (ok : Certified x) (prec : Scales c sc) (prec' : Scales c sc')
    (left : Ready x.file c sc s xs) (right : Ready x.file c sc' t ys)
    (vis : Visible c.hub v) (opening : Opening v s t)
    (parallel : Parallel c v (xs.map Call.attempt) (ys.map Call.attempt)) :
    SameOutcome v (run x.file c s xs) (run x.file c t ys) := by
  rw [journal ok prec left,journal ok prec' right]
  exact CodeC10N3xLocality.history ok.toCertified prec prec' vis opening parallel

theorem committed {names : Names n} {scope : String}
    (ok : Certified x) (precision : Scales c sc) (ready : Ready x.file c sc s xs)
    (prior : Invariant c s.book s.ledger s.paid)
    {codec : ResponseTokens.Codecs} {keys : ClientEcho.Credentials}
    {pop : SignerTimeline.Population} {es : List (SignerTimeline.Event pop)}
    {idle : List Nat} {texts : List String}
    (approved : approve codec keys es idle texts
      ((run x.file c s xs).ops.map (packet names scope)) = true) :
    let out := run x.file c s xs
    let final := out.final
    let ps := out.ops.map (packet names scope)
    permitted c (xs.map Call.attempt) out ∧ Reconciled s out ∧
    Invariant c final.book final.ledger final.paid ∧ s.paid ≤ final.paid ∧
    (∀ who, who ≠ c.hub.vault → ∀ coin,
      s.ledger.balance coin who ≤ final.ledger.balance coin who +
        ((xs.map Call.attempt).map (authorized c coin who)).sum) ∧
    ∃ records : List (Option Pair), History x ps records ∧ records.mapM combine = some ps ∧
      ∀ ch b, List.IsPrefix b (stream ch ps) → Safe codec es idle texts b := by
  rw [journal ok precision ready] at approved ⊢
  exact CodeC10N3xJournal.committed ok.toCertified precision prior approved

end SoraSwap.CodeC10N3xHistory
