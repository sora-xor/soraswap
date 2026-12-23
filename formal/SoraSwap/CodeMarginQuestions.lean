/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginSpec

/-! Classify the Boolean queries that affect the instruction trace. -/
namespace SoraSwap.CodeMarginQuestions
open CodeMarginMachine (Event Path Cell answer)
open CodeMarginSpec (spec paths exhaustive)

inductive Question where
  | listed | bound | linked | configured | approved | found | explicit
  | owner | controller | matched | self | positive | funded | sufficient | authorized | within
  | weightLow | weightHigh | thresholdLow | thresholdHigh | penaltyLow | penaltyHigh
  | zero | shifted | safe | unhealthy | capped | payment
  deriving DecidableEq, Repr

def test (op : Nat) (a b : Cell) : Option Question :=
  match op,a,b with
  | 0x5f,.authority,.field (.key 1 _) => some .owner
  | 0x5f,.authority,.field (.key 20 _) => some .controller
  | 0x5f,.market,.field (.key 15 _) => some .matched
  | 0x5f,.field (.key 23 _),.authority => some .self
  | 0x1012b,.weight,.lit 41 => some .weightLow
  | 0x1012a,.weight,.lit 13 => some .weightHigh
  | 0x1012b,.threshold,.lit 41 => some .thresholdLow
  | 0x1012a,.threshold,.lit 13 => some .thresholdHigh
  | 0x1012c,.penalty,.lit 41 => some .penaltyLow
  | 0x1012a,.penalty,.lit 45 => some .penaltyHigh
  | 0x1014e,.qty,.lit 12 => some .positive
  | 0x1014f,.field (.key 3 _),.qty => some .funded
  | 0x1014f,.qty,.field (.key 5 _) => some .sufficient
  | 0x1014f,.field (.key 5 _),.qty => some .within
  | 0x1014d,.addQ ..,_ => some .authorized
  | 0x1014a,.field (.key 5 _),.lit 12 => some .zero
  | 0x10128,.mulDiv ..,.mulDiv .. => some .shifted
  | 0x1012c,.field (.key 6 _),.field (.key 32 _) => some .safe
  | 0x10129,.field (.key 6 _),.field (.key 32 _) => some .unhealthy
  | 0x1014e,.seize ..,.field (.key 3 _) => some .capped
  | 0x1014e,_,.lit 12 => some .payment
  | _,_,_ => none

def ask : Event → Option Question
  | .lookup (.key 37 _) => some .configured
  | .lookup (.key 18 _) => some .approved
  | .lookup (.key _ (.encoded _ .market)) => some .listed
  | .lookup (.key _ (.encoded _ (.field _))) => some .linked
  | .lookup (.key _ _) => some .bound
  | .definition (.field (.key 33 _)) => some .found
  | .explicit (.field (.key 33 _)) => some .explicit
  | .test op a b => test op a b
  | _ => none

def refresh : CodeMarginMachine.Recalc → List (Question × Bool)
  | .zero => [(.zero,true)]
  | .normal => [(.zero,false),(.linked,true),(.shifted,false)]
  | .shifted => [(.zero,false),(.linked,true),(.shifted,true)]

def required : Path → List (Question × Bool)
  | .main => []
  | .health b => [(.bound,b)]
  | .market b => [(.listed,b)]
  | .approval b => [(.approved,b)]
  | .penalty b => [(.configured,b)]
  | .register .duplicate => [(.listed,true)]
  | .register .lowWeight => [(.listed,false),(.weightLow,false)]
  | .register .highWeight => [(.listed,false),(.weightLow,true),(.weightHigh,false)]
  | .register .lowThreshold => [(.listed,false),(.weightLow,true),(.weightHigh,true),(.thresholdLow,false)]
  | .register .highThreshold => [(.listed,false),(.weightLow,true),(.weightHigh,true),(.thresholdLow,true),(.thresholdHigh,false)]
  | .register .saved => [(.listed,false),(.weightLow,true),(.weightHigh,true),(.thresholdLow,true),(.thresholdHigh,true)]
  | .configure .missing => [(.listed,false)]
  | .configure .wrong => [(.listed,true),(.controller,false)]
  | .configure .low => [(.listed,true),(.controller,true),(.penaltyLow,false)]
  | .configure .high => [(.listed,true),(.controller,true),(.penaltyLow,true),(.penaltyHigh,false)]
  | .configure .saved => [(.listed,true),(.controller,true),(.penaltyLow,true),(.penaltyHigh,true)]
  | .deposit .missing => [(.listed,false)]
  | .deposit .zero => [(.listed,true),(.positive,false)]
  | .deposit .wrong => [(.listed,true),(.positive,true),(.bound,true),(.owner,false)]
  | .deposit .other => [(.listed,true),(.positive,true),(.bound,true),(.owner,true),(.matched,false)]
  | .deposit .opened => [(.listed,true),(.positive,true),(.bound,false),(.self,false),(.zero,true)]
  | .withdraw .absent => [(.bound,false)]
  | .withdraw .wrong => [(.bound,true),(.owner,false)]
  | .withdraw .zero => [(.bound,true),(.owner,true),(.positive,false)]
  | .withdraw .short => [(.bound,true),(.owner,true),(.positive,true),(.funded,false)]
  | .approve .absent => [(.bound,false)]
  | .approve .wrong => [(.bound,true),(.owner,false)]
  | .approve .other => [(.bound,true),(.owner,true),(.matched,false)]
  | .approve .short => [(.bound,true),(.owner,true),(.matched,true),(.sufficient,false)]
  | .approve .saved => [(.bound,true),(.owner,true),(.matched,true),(.sufficient,true)]
  | .lock .missing => [(.listed,false)]
  | .lock .wrong => [(.listed,true),(.controller,false)]
  | .lock .absent => [(.listed,true),(.controller,true),(.bound,false)]
  | .lock .other => [(.listed,true),(.controller,true),(.bound,true),(.matched,false)]
  | .lock .zero => [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,false)]
  | .release .missing => [(.listed,false)]
  | .release .wrong => [(.listed,true),(.controller,false)]
  | .release .absent => [(.listed,true),(.controller,true),(.bound,false)]
  | .release .other => [(.listed,true),(.controller,true),(.bound,true),(.matched,false)]
  | .release .zero => [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,false)]
  | .release .short => [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,true),(.within,false)]
  | .liquidate .absent => [(.bound,false)]
  | .liquidate .healthy => [(.bound,true),(.linked,true),(.unhealthy,false)]
  | .liquidate .missing => [(.bound,true),(.linked,true),(.unhealthy,true),(.found,false)]
  | .deposit (.self true) => [(.listed,true),(.positive,true),(.bound,false),(.self,true)]
  | .deposit (.self false) =>
    [(.listed,true),(.positive,true),(.bound,true),(.owner,true),(.matched,true),(.self,true)]
  | .deposit (.added c) =>
    [(.listed,true),(.positive,true),(.bound,true),(.owner,true),(.matched,true),(.self,false)] ++
      refresh c
  | .withdraw (.checked c b) =>
    [(.bound,true),(.owner,true),(.positive,true),(.funded,true),(.linked,true),(.safe,b)] ++
      refresh c
  | .lock (.denied b) =>
    [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,true),
     (.approved,b),(.authorized,false)]
  | .lock (.saved b) =>
    [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,true),
     (.approved,true),(.authorized,true),(.zero,false),(.linked,true),(.shifted,b)]
  | .release (.saved c) =>
    [(.listed,true),(.controller,true),(.bound,true),(.matched,true),(.positive,true),(.within,true)] ++
      refresh c
  | .liquidate (.settled e c b p) =>
    [(.bound,true),(.linked,true),(.unhealthy,true),(.found,true),(.explicit,e),
     (.configured,c),(.capped,b),(.payment,p)]

def included (p : Path) (v : Event) :=
  match ask v,answer p v with
  | none,none =>
    match v with
    | .publish _ | .payment .. | .write .. => true
    | _ => false
  | some q,some b => (required p).contains (q,b)
  | _,_ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked : paths.all (fun p => (spec p).log.all (included p)) = true := by decide +kernel

theorem agrees {p : Path} {f : Question → Bool}
    (same : ∀ q b, (q,b) ∈ required p → f q = b) :
    ∀ v ∈ (spec p).log, answer p v = (ask v).map f := by
  intro v mem
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked _ (exhaustive p)) _ mem
  unfold included at h
  split at h <;> try contradiction
  · rename_i _ _ qa ab
    rw [qa,ab]; rfl
  · rename_i q b qa ab
    rw [qa,ab,Option.map_some,same q b (List.contains_iff_mem.mp h)]

end SoraSwap.CodeMarginQuestions
