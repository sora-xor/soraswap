/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmSpec

/-! Classify the host queries and check their relevance to every path.
The complete operands, call sites and modes are fixed by the transcript theorem. -/
namespace SoraSwap.CodeFarmQuestions
open CodeFarmMachine (Path Event answer)
open CodeFarmSpec (spec)

def paths : List Path :=
  [.config,.state,.initFarm,
   .main,.sync,.stake none,
   .claim none,.unstake none,.owner none,
   .debt none,.move none,.carry none,
   .advance .rewind,.advance .same,.advance .empty,
   .advance .idle,.advance .unfunded,.checked true,
   .fund true,.mirror true,.stake (some true),
   .unstake (some true),.owner (some true),.debt (some true),
   .move (some true),.carry (some true),.accrue true .empty,
   .claim (some (true,true)),.advance (.emit true true),.accrue true (.simple true),
   .accrue true (.fractional true true true),.accrue true (.fractional true true false),.accrue true (.fractional true false true),
   .accrue true (.fractional true false false),.claim (some (true,false)),.advance (.emit true false),
   .accrue true (.simple false),.accrue true (.fractional false true true),.accrue true (.fractional false true false),
   .accrue true (.fractional false false true),.accrue true (.fractional false false false),.checked false,
   .fund false,.mirror false,.stake (some false),
   .unstake (some false),.owner (some false),.debt (some false),
   .move (some false),.carry (some false),.accrue false .empty,
   .claim (some (false,true)),.advance (.emit false true),.accrue false (.simple true),
   .accrue false (.fractional true true true),.accrue false (.fractional true true false),.accrue false (.fractional true false true),
   .accrue false (.fractional true false false),.claim (some (false,false)),.advance (.emit false false),
   .accrue false (.simple false),.accrue false (.fractional false true true),.accrue false (.fractional false true false),
   .accrue false (.fractional false false true),.accrue false (.fractional false false false)]

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

inductive Question where
  | fixed | bound | stored | owner | positive | enough | self | found | explicit | payable
  | valid | zero | noRem | staked | remainder | owed | earned | sole | changed
  | forward | same | active | running | funded | cap | emitting
  deriving DecidableEq, Repr

def ask : Event → Option Question
  | .lookup (.key 6 _) => some .stored
  | .lookup (.key 1 _) | .lookup (.key 14 _) | .lookup (.key 20 _) | .lookup (.key 32 _) => some .bound
  | .lookup _ => some .fixed
  | .convert _ => some .valid
  | .definition _ => some .found
  | .explicit _ => some .explicit
  | .test 583 0x5f .. => some .owner
  | .test 1626 0x5f .. => some .self
  | .test 879 0x1014e .. => some .payable
  | .test 2549 0x1014f .. => some .enough
  | .test 1181 0x1014e .. | .test 1618 0x1014e .. | .test 1806 0x1014e ..
  | .test 2496 0x1014e .. => some .positive
  | .test 629 0x1014a .. => some .zero
  | .test 650 0x10127 .. => some .noRem
  | .test 124 0x1014e .. | .test 416 0x1014e .. => some .staked
  | .test 374 0x1012b .. => some .remainder
  | .test 383 0x1012b .. => some .owed
  | .test 166 0x1012b .. => some .earned
  | .test 255 0x1014a .. => some .sole
  | .test 506 0x1010e .. => some .changed
  | .test 2138 0x1010f .. => some .forward
  | .test 2148 0x1010a .. => some .same
  | .test 2173 0x1014e .. => some .active
  | .test 2443 0x1014e .. => some .running
  | .test 2454 0x1014e .. => some .funded
  | .test 2240 0x1014e .. => some .cap
  | .test 2252 0x1014e .. => some .emitting
  | _ => none

abbrev Checks := List (Question × Bool)

def advance : CodeFarmMachine.Advance → Checks
  | .rewind => [(.forward,false)]
  | .same => [(.forward,true),(.same,true)]
  | .empty => [(.forward,true),(.same,false),(.active,false)]
  | .idle => [(.forward,true),(.same,false),(.active,true),(.running,false)]
  | .unfunded => [(.forward,true),(.same,false),(.active,true),(.running,true),(.funded,false)]
  | .emit cap b => [(.forward,true),(.same,false),(.active,true),(.running,true),(.funded,true),
      (.cap,cap),(.emitting,b)]

def accrue : CodeFarmMachine.Accrual → Checks
  | .empty => [(.staked,false)]
  | .simple b => [(.staked,true),(.remainder,false),(.owed,false),(.changed,b)]
  | .fractional r earned sole =>
    [(.staked,true),(.remainder,r),(.earned,earned),(.sole,sole)] ++ if r then [] else [(.owed,true)]

def required : Path → Checks
  | .owner none | .debt none => [(.bound,false)]
  | .owner (some b) => [(.bound,true),(.owner,b)]
  | .debt (some b) => [(.bound,true),(.stored,b)]
  | .mirror b => [(.bound,b)]
  | .claim none => [(.bound,true),(.found,false)]
  | .claim (some (e,b)) => [(.bound,true),(.found,true),(.explicit,e),(.payable,b)]
  | .fund b => [(.positive,b)]
  | .stake none | .move none | .unstake none => [(.positive,false)]
  | .stake (some b) => [(.positive,true),(.bound,!b)]
  | .move (some b) => [(.positive,true),(.self,b)]
  | .unstake (some b) => [(.positive,true),(.bound,true),(.enough,b)]
  | .checked b => [(.valid,b)]
  | .carry none => [(.zero,true)]
  | .carry (some b) => [(.zero,false),(.noRem,!b)]
  | .advance a => advance a
  | .accrue b a => [(.bound,true),(.stored,b)] ++ accrue a
  | _ => []

def included (p : Path) (v : Event) :=
  match ask v,answer p v with
  | none,none =>
    match v with
    | .call .. | .publish _ | .payment .. | .write .. => true
    | _ => false
  | some q,some b => ((Question.fixed,true) :: required p).contains (q,b)
  | _,_ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem checked : paths.all (fun p => (spec p).log.all (included p)) = true := by decide +kernel

theorem agrees {p : Path} {f : Question → Bool}
    (same : ∀ q b, (q,b) ∈ ((Question.fixed,true) :: required p) → f q = b) :
    ∀ v ∈ (spec p).log, answer p v = (ask v).map f := by
  intro v mem
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked _ (exhaustive p)) _ mem
  unfold included at h
  split at h <;> try contradiction
  · rename_i _ _ qa ab
    rw [qa,ab]; rfl
  · rename_i q b qa ab
    rw [qa,ab,Option.map_some,same q b (List.contains_iff_mem.mp h)]

end SoraSwap.CodeFarmQuestions
