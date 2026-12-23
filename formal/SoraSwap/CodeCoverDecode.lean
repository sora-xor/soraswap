/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverGuards

/-! Recognize the effects and final registers of successful frames.
There are two successful forms for registration (scale source) and
closure (with or without a moved row). Abort transcripts never parse. -/
namespace SoraSwap.CodeCoverDecode
open CodeCoverQuestions (Subject Answers)
open CodeCoverMachine (Path Event Result Cell)
open CodeCoverSpec (atKey keyAt global setRow setAt put addQ addI subQ subI done)
open CodePolicy (Loaded)

def effect : Event → Bool
  | .lookup _ | .publish _ => false
  | .test pc .. => pc == 5731
  | _ => true

def project (r : Result) : Result := {r with log := r.log.filter effect}

def sale (explicit : Bool) : Result :=
  let coin := global 46
  let scale := if explicit then Cell.scale coin else Cell.lit 105
  let rounded := Cell.div 0x10147 .payout (.lit 101) scale (.raw 2)
  let policy := global 58
  let slot := addI (global 18) (.lit 19)
  let row := fun i => setAt i policy
  done [.definition coin,.explicit coin,.test 5731 0x1014a rounded .payout,
    .call 5878 .balance [],.call 5917 .balance [],
    put 58 4 (addI policy (.lit 19)),.call 5979 .move [.authority,global 27,.premium],
    put 16 15 (addQ (global 16) .payout),put 52 15 (addQ (global 52) .premium),
    put 18 4 slot,setAt 20 slot 4 policy,row 17 4 slot,row 5 1 .authority,
    row 90 79 .lower,row 91 79 .upper,row 14 15 .payout,row 75 4 .term,
    row 85 4 .duration,row 92 4 .observations,row 93 15 .notional,row 94 15 .premium,
    row 22 4 (.lit 19),row 74 4 .height,row 86 4 (.lit 21),row 81 4 (.lit 21),
    row 95 4 (.lit 21),row 76 4 (.lit 21),row 77 4 (.lit 84),row 78 79 (.lit 83),
    row 80 4 (.lit 21),row 70 15 (.lit 23),row 72 4 (.lit 21)] policy

def closure (shift : Bool) : Result :=
  let moved := Cell.field (keyAt 20 (global 18))
  let swap := [setAt 20 (atKey 17) 4 moved,setAt 17 moved 4 (atKey 17)]
  done ([put 16 15 (subQ (global 16) (atKey 14))] ++
    (if shift then swap else []) ++
    [setAt 20 (global 18) 4 (.lit 21),setRow 17 4 (.lit 21),
     put 18 4 (subI (global 18) (.lit 19)),setRow 22 4 .status])

def shape (variant : Bool) : Subject → Result
  | .move => done [.payment 2055 0x2c [.src,.dst,global 46,.qty,.raw 0]]
  | .balance => done [.cash (global 27) (global 46)] (.cash (global 27) (global 46))
  | .fund => done [.call 1286 .move [.authority,global 27,.qty]]
  | .withdraw => done [.call 7200 .ownerCheck [],.call 7215 .balance [],
      .call 7252 .move [global 27,.dst,.qty]]
  | .route => done [.call 6778 .existsCheck [.id],.call 6877 .balance [],
      .call 6925 .pay [.id]] (.out 6925)
  | .push => done [.call 4286 .existsCheck [.id],.call 4385 .pay [.id]] (.out 4385)
  | .pay => done [.call 2709 .move [global 27,atKey 5,atKey 14],.call 2717 .close [.id,.lit 71],
      put 53 15 (addQ (global 53) (atKey 14)),setRow 70 15 (atKey 14)] (atKey 14)
  | .close => closure variant
  | .register => sale variant
  | .ownerCheck | .existsCheck => done []

/-- Pin the entire successful trace as well as the independent effect shape.
In particular, another comparison at the same PC cannot reuse a reply. -/
def path (b : Bool) : Subject → Path
  | .fund => .fund true
  | .withdraw => .withdraw .send
  | .push => .push .pay
  | .route => .route .pay
  | .pay => .pay .send
  | .close => if b then .close .swap else .close .last
  | .register => .pricing b .sold
  | .balance => .balance
  | .ownerCheck => .ownerCheck true
  | .existsCheck => .existsCheck true
  | .move => .move false

def parse (m : Subject) (r : Result) :=
  [false,true].find? fun b => shape b m == project r && CodeCoverSpec.spec (path b m) == r

theorem complete {m r b} (h : parse m r = some b) :
    shape b m = project r ∧ CodeCoverSpec.spec (path b m) = r := by
  unfold parse at h
  exact (by simpa using List.find?_some h)

theorem aborted {m : Subject} {t n : Nat} (log : List Event) :
    parse m ⟨.aborted t n,log⟩ = none := by cases m <;> rfl

def expected : Path → Option Bool
  | .pricing b .sold => some b
  | .close .swap => some true
  | .close .last | .ownerCheck true | .existsCheck true | .move false | .balance
  | .fund true | .withdraw .send | .route .pay | .push .pay | .pay .send => some false
  | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem recognized (p : Path) (m : Subject) (frame : p.frame = m.frame) :
    parse m (CodeCoverSpec.spec p) = expected p := by
  cases p <;> cases m <;> simp [Path.frame,Subject.frame] at frame
  all_goals repeat' first | decide +kernel | (rename_i x; cases x)

def decode (file : CodeImage.File) (m : Subject) (f : Answers) :=
  (CodeCoverGuards.inspect file m f).bind (parse m)

theorem decoded {x : Loaded} (h : CodeCoverImage.Checked x) (m : Subject) {f : Answers}
    (fixed : f .fixed = true) : decode x.file m f = expected (CodeCoverSelect.select m f) := by
  rw [decode,CodeCoverGuards.actual h m fixed,Option.bind_some]
  exact recognized _ _ (CodeCoverSelect.answers m fixed).1

end SoraSwap.CodeCoverDecode
