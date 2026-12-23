/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinPayload
import SoraSwap.CodeBinPrivacy

/-!
Re-read just the visited keys, including dust and dry bins. Each row
keeps the exact ten arguments supplied to the checked view and the
returned ticks. Folding the rows recovers the complete execution trace.
-/
namespace SoraSwap.CodeBinTranscript
open CodeBinEval (Arguments Host)
open CodeBinWalk (Trace walk left stop done prepend)
open CodeBinOffer (args gross physical)
open CodeBinPayload (fields compact Fits)
open CodeImage (File)
open SwapExecution (Pool)

structure Row where
  key : Int
  query : Arguments
  paid : Nat

def Row.request (r : Row) := (AssetPayload.encode (fields r.query)).getD ""

def Row.used (p : Pool) (r : Row) :=
  gross p.cfg (p.read r.key) r.query.amount r.paid

def collect (f : File) (e : Host) (p : Pool) (step : Int) : List Int → Nat → Option (List Row)
  | [],_ => some []
  | k::ks,amount => do
    let query := args p.cfg (p.read k) (physical p k) step amount
    let paid ← CodeBinImage.run f e query
    let row := Row.mk k query paid
    return row :: (← collect f e p step ks (left amount (row.used p) paid))

def rebuild (p : Pool) : List Row → Nat → Trace
  | [],amount => stop amount
  | r::rs,amount => prepend p r.key (r.used p) r.paid
      (rebuild p rs (left amount (r.used p) r.paid))

variable {f g : File} {e other : Host} {p : Pool} {step : Int}
  {amount fuel : Nat} {ks : List Int} {t : Trace} {rows : List Row}

theorem keys (p : Pool) (w : List Row) (amount : Nat) :
    (rebuild p w amount).visits = w.map Row.key := by
  induction w generalizing amount with
  | nil => rfl
  | cons r rs ih =>
    rw [rebuild,prepend]
    split <;> simp only [List.map_cons,ih]

theorem recorded (ok : walk f e p step fuel ks amount = some t) :
    ∃ rs, collect f e p step t.visits amount = some rs ∧ rebuild p rs amount = t := by
  induction fuel generalizing ks amount t with
  | zero =>
    simp only [walk,Option.some.injEq] at ok
    subst t
    exact ⟨[],rfl,rfl⟩
  | succ fuel ih =>
    cases ks with
    | nil =>
      simp only [walk,Option.some.injEq] at ok
      subst t
      exact ⟨[],rfl,rfl⟩
    | cons k ks =>
      by_cases allowed : p.allowed k = true
      · let q := args p.cfg (p.read k) (physical p k) step amount
        simp only [walk,allowed,Bool.not_true,Bool.false_eq_true,ite_false,CodeBinOffer.read,
          Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,⟨paid,reply,rfl⟩,ok⟩ := ok
        let row : Row := ⟨k,q,paid⟩
        let rem := left amount (row.used p) paid
        obtain ⟨tail,rest,rfl⟩ : ∃ tail,
            (if done p k rem paid then some (stop rem) else walk f e p step fuel ks rem) =
              some tail ∧ prepend p k (row.used p) paid tail = t := by
          change (if done p k rem paid then
            (some (stop rem)).bind (fun tail => some (prepend p k (row.used p) paid tail))
            else (walk f e p step fuel ks rem).bind
              (fun tail => some (prepend p k (row.used p) paid tail))) = some t at ok
          split at ok <;> rename_i cond <;> simp only [cond,Bool.false_eq_true,ite_true,ite_false] <;>
            simpa only [Option.bind_eq_some_iff,Option.some.injEq] using ok
        have collected : ∃ rs, collect f e p step tail.visits rem = some rs ∧
            rebuild p rs rem = tail := by
          by_cases final : done p k rem paid = true
          · rw [ite_eq_left final,Option.some.injEq] at rest
            subst tail
            exact ⟨[],rfl,rfl⟩
          · rw [ite_eq_right final] at rest
            exact ih rest
        obtain ⟨rs,read,rebuilt⟩ := collected
        refine ⟨row :: rs,?_,?_⟩
        · have visits (g : Nat) : (prepend p k g paid tail).visits = k :: tail.visits := by
            unfold prepend
            split <;> rfl
          rw [visits,collect]
          simp only [reply,Option.bind_eq_bind,Option.bind_some]
          change (collect f e p step tail.visits rem).bind (fun xs => some (row :: xs)) = _
          rw [read]
          rfl
        · rw [rebuild,rebuilt]
      · simp [walk,allowed] at ok
        subst t
        exact ⟨[],rfl,rfl⟩

theorem transcript (ok : CodeBinReplay.simulate f e p step amount = some t) :
    ∃ rs, collect f e p step t.visits amount = some rs ∧ rs.map Row.key = t.visits ∧
      rebuild p rs amount = t := by
  unfold CodeBinReplay.simulate at ok
  rw [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,go⟩ := ok
  obtain ⟨rs,read,exactly⟩ := recorded go
  exact ⟨rs,read,exactly ▸ (keys p rs amount).symm,exactly⟩

theorem answered (ok : collect f e p step ks amount = some rows) :
    ∀ r ∈ rows, CodeBinImage.run f e r.query = some r.paid := by
  induction ks generalizing amount rows with
  | nil =>
    simp only [collect,Option.some.injEq] at ok
    simp [← ok]
  | cons k ks ih =>
    simp only [collect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨v,reply,rs,read,rfl⟩ := ok
    intro r hit
    rcases List.mem_cons.mp hit with rfl | mem
    · exact reply
    · exact ih read r mem

theorem independent (leftImage : CodeBinBundle.Checked f) (rightImage : CodeBinBundle.Checked g)
    (same : CodeBinPrivacy.visible e = CodeBinPrivacy.visible other) (p : Pool) (step : Int)
    (ks : List Int) (amount : Nat) :
    collect f e p step ks amount = collect g other p step ks amount := by
  induction ks generalizing amount with
  | nil => rfl
  | cons k ks ih =>
    simp only [collect,CodeBinPrivacy.response leftImage rightImage same,ih]

def readable (rs : List Row) :=
  rs.all fun r => compact (some r.request) == some r.query

theorem readable_iff :
    readable rows = true ↔ ∀ r ∈ rows, Fits r.query := by
  have present (r : Row) : AssetPayload.encode (fields r.query) = some r.request := by rfl
  simp only [readable,List.all_eq_true,beq_iff_eq,CodeBinPayload.compactExact,present,and_true]

theorem wire (ok : collect f e p step ks amount = some rows) (accepted : readable rows = true) :
    ∀ r ∈ rows, (compact (some r.request)).bind (CodeBinImage.run f e) = some r.paid := by
  intro r mem
  have decoded := beq_iff_eq.mp (List.all_eq_true.mp accepted r mem)
  rw [decoded,Option.bind_some]
  exact answered ok r mem

end SoraSwap.CodeBinTranscript
