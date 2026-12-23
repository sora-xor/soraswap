/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaViewStep
import SoraSwap.CodeRwaSpec

/-! Public queries. Registration tests read the presence of an
account, never the value of that account. Tuple cells stay ordered. -/
namespace SoraSwap.CodeRwaViewTrace
open CodeRwaViewStep (Case Receipt execute interpret)
open CodeRwaViews (known)
open CodeRwaMachine (Cell Event)
open CodeRwaSpec (market ticket)
open CodePolicy (Loaded)

def bit (b : Bool) : Cell := if b then .lit 12 else .lit 21

def value (b : Bool) (i fallback : Nat) : Cell := if b then .field i else .lit fallback

def spec : Case → Receipt
  | .main => ⟨[],[.lit 12]⟩
  | .subject => ⟨[],[.subject]⟩
  | .market r p q h =>
    ⟨[2,26,28,29].map (fun i => .lookup (market i)),
      [bit r,value p 26 22,value q 28 23,value h 29 21]⟩
  | .state r q y h =>
    ⟨[13,16,31,10].map (fun i => .lookup (ticket i)),
      [bit r,value q 16 23,value y 31 23,value h 10 21]⟩
  | .terms p y d =>
    ⟨[33,31,34].map (fun i => .lookup (ticket i)),
      [value p 33 22,value y 31 23,value d 34 21]⟩
  | .window w => ⟨[.lookup (market 46)],[value w 46 54]⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem exact_run (p : Case) : execute known p = some (spec p) := by
  cases p with
  | main | subject => decide +kernel
  | market a b c d | state a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  | terms a b c => cases a <;> cases b <;> cases c <;> decide +kernel
  | window w => cases w <;> decide +kernel

theorem image {x : Loaded} (ok : CodeRwaViews.Checked x) (p : Case) :
    interpret x.file p = some (spec p) := by
  rw [interpret,ok.code,exact_run]

theorem readOnly {x : Loaded} (ok : CodeRwaViews.Checked x) {p : Case} {r : Receipt}
    (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, ∃ key, e = Event.lookup key) ∧ r.values.length = p.view.width := by
  rw [image ok] at seen
  cases Option.some.inj seen
  cases p <;> simp [spec,Case.view,CodeRwaViews.View.width]

end SoraSwap.CodeRwaViewTrace
