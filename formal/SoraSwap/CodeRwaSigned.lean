/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaPresence
import SoraSwap.CodeRwaGuards

/-!
Admin inputs after ABI decoding. NAV is a signed fixed-point numerator
at scale 28. Share quantities are unsigned. Converting to the directory's
natural numbers preserves the first failed guard, and no successful
execution can have lost any input through this conversion.
-/
namespace SoraSwap.CodeRwaSigned
open CodeRwaDirectory (Directory config view target)
open CodeRwaMachine (Path Result interpret)
open CodeRwaDecode (packets writes)
open CodeRwaSelect (Encoding)
open CodeRwaSpec (spec)
open CodeRwaGuards (issuance concrete)
open CodePolicy (Loaded)

variable {n m v : Nat}

inductive Admin where
  | issue (price : Int) (total : Nat)
  | report (price : Int) (total : Nat) (status : Int)
  | window (slots : Int)
  deriving DecidableEq, Repr

def Negative : Admin → Prop
  | .issue p _ => p < 0
  | .report p _ h => p < 0 ∨ h < 0
  | .window w => w < 0

def normalized : Admin → Admin
  | .issue p t => .issue p.toNat t
  | .report p t h => .report p.toNat t h.toNat
  | .window w => .window w.toNat

/-- Signed source decisions in contract order, including earlier failures. -/
def source (d : Directory n m v) (k : Fin v) (a : Fin n) : Admin → Path
  | .issue p t =>
    if (d.markets k).isSome then .issue .taken
    else if p ≤ 0 then .issue .price
    else if t = 0 then .issue .supply
    else .issue .ok
  | .report p t h =>
    match d.markets k with
    | none => .report .missing
    | some w =>
      if a ≠ w.controller then .report .controller
      else if p ≤ 0 then .report .price
      else if h < 1 then .report .low
      else if 3 < h then .report .high
      else if t < w.reserved then .report .short
      else .report .ok
  | .window period =>
    match d.markets k with
    | none => .window .missing
    | some w =>
      if a ≠ w.controller then .window .controller
      else if period < 1 then .window .low
      else if 1000000 < period then .window .high
      else .window .ok

def projected (z : Encoding) (d : Directory n m v) (k : Fin v) (a : Fin n) (slot : Nat) :
    Admin → Path
  | .issue p t => CodeRwaSelect.issue (d.markets k).isSome p.toNat t
  | .report p t h => CodeRwaPresence.choice z d k a slot (.report p.toNat t h.toNat)
  | .window w => CodeRwaPresence.choice z d k a slot (.window w.toNat)

def trace (f : CodeImage.File) (z : Encoding) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (slot : Nat) : Admin → Option Result
  | .issue p t => interpret f (CodeRwaSelect.issue (d.markets k).isSome p.toNat t)
  | .report p t h => CodeRwaShared.trace f z d k a slot (.report p.toNat t h.toNat)
  | .window w => CodeRwaShared.trace f z d k a slot (.window w.toNat)

def execute (f : CodeImage.File) (z : Encoding) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (slot share nav tick : Nat) :
    Admin → Option (Directory n m v)
  | .issue p t => CodeRwaShared.issue f d k a share nav tick p.toNat t
  | .report p t h => CodeRwaShared.execute f z auth d k a slot (.report p.toNat t h.toNat)
  | .window w => CodeRwaShared.execute f z auth d k a slot (.window w.toNat)

variable {x : Loaded} {z : Encoding} {d : Directory n m v} {k : Fin v} {a : Fin n}
  {slot : Nat} {op : Admin}

/-- Signed comparisons agree at the actual service operands, even when
    an earlier guard prevents the test from being reached. -/
theorem guards (z : Encoding) (c : Redemption.Config n) (s : Redemption.State n m)
    (a : Fin n) (slot : Nat) (p : Int) (t : Nat) (h w : Int) :
    let report := concrete z c s a slot (.report p.toNat t h.toNat)
    let window := concrete z c s a slot (.window w.toNat)
    issuance p.toNat t 0x1012b .price (.lit 22) = some (decide (0 < p)) ∧
    issuance p.toNat t 0x1014e .total (.lit 23) = some (decide (0 < t)) ∧
    report 0x1012b .price (.lit 22) = some (decide (0 < p)) ∧
    report 0x1010f .status (.lit 12) = some (decide (1 ≤ h)) ∧
    report 0x1010d .status (.lit 19) = some (decide (h ≤ 3)) ∧
    report 0x1014f .total (.field 18) = some (decide (s.reserved ≤ t)) ∧
    window 0x1010f .period (.lit 12) = some (decide (1 ≤ w)) ∧
    window 0x1010d .period (.lit 47) = some (decide (w ≤ 1000000)) := by
  have price : (0 < p) = (0 < p.toNat) := propext (by omega)
  have low : (1 ≤ h) = (1 ≤ h.toNat) := propext (by omega)
  have high : (h ≤ 3) = (h.toNat ≤ 3) := propext (by omega)
  have small : (1 ≤ w) = (1 ≤ w.toNat) := propext (by omega)
  have big : (w ≤ 1000000) = (w.toNat ≤ 1000000) := propext (by omega)
  simp only [price,low,high,small,big]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem classified (z : Encoding) (d : Directory n m v) (k : Fin v) (a : Fin n)
    (slot : Nat) (op : Admin) :
    projected z d k a slot op = source d k a op := by
  have price (p : Int) : p.toNat = 0 ↔ p ≤ 0 := by omega
  have low (h : Int) : h.toNat < 1 ↔ h < 1 := by omega
  have high (t : Nat) (h : Int) : t < h.toNat ↔ (t : Int) < h := by omega
  cases op <;> cases hit : d.markets k <;>
    simp only [projected,source,CodeRwaPresence.choice,target,hit,CodeRwaSelect.select,
      CodeRwaSelect.issue,CodeRwaSelect.report,CodeRwaSelect.window,price,low,high] <;> rfl

theorem observed (ok : CodeRwaImage.Checked x) (z : Encoding) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (slot : Nat) (op : Admin) :
    trace x.file z d k a slot op = some (spec (source d k a op)) := by
  rw [← classified z d k a slot op]
  cases op <;> cases hit : d.markets k <;>
    simp only [trace,CodeRwaShared.trace,projected,CodeRwaPresence.choice,target,hit,
      CodeRwaTrace.image ok]

private theorem failed (d : Directory n m v) (k : Fin v) (a : Fin n) (bad : Negative op) :
    ∃ code, (spec (source d k a op)).final = .aborted 4 code := by
  cases op <;> simp only [Negative] at bad <;> simp only [source]
  all_goals repeat' first | exact ⟨_,rfl⟩ | omega | split

theorem rejected (ok : CodeRwaImage.Checked x) (z : Encoding) (d : Directory n m v)
    (k : Fin v) (a : Fin n) (slot : Nat) (bad : Negative op) :
    ∃ r code, trace x.file z d k a slot op = some r ∧ r.final = .aborted 4 code ∧
      packets r.log = [] ∧ writes r.log = [] := by
  obtain ⟨code,abort⟩ := failed d k a bad
  have clean := List.all_eq_true.mp CodeRwaPost.clean _ (CodeRwaSpec.exhaustive (source d k a op))
  simp [CodeRwaPost.noEffects,abort] at clean
  exact ⟨_,code,observed ok z d k a slot op,abort,clean⟩

theorem preserved (ok : CodeRwaImage.Checked x) {r : Result} {value : CodeRwaMachine.Cell}
    (seen : trace x.file z d k a slot op = some r) (done : r.final = .returned value) :
    normalized op = op := by
  have nonnegative : ¬ Negative op := by
    intro bad
    obtain ⟨_,_,tr,abort,_⟩ := rejected ok z d k a slot bad
    cases Option.some.inj (tr.symm.trans seen)
    rw [abort] at done
    contradiction
  cases op <;> simp only [Negative] at nonnegative <;> simp [normalized] <;> omega

private theorem stopped {f : CodeImage.File} {act : Redemption.Action m}
    {r : Result} {code : Nat} (auth : Ledger.Admit n)
    (seen : CodeRwaShared.trace f z d k a slot act = some r)
    (abort : r.final = .aborted 4 code) :
    CodeRwaShared.execute f z auth d k a slot act = none := by
  cases found : d.markets (target d k act) with
  | none => simp [CodeRwaShared.execute,found]
  | some w =>
    simp only [CodeRwaShared.trace,found] at seen
    simp [CodeRwaShared.execute,found,CodeRwaCommit.execute,CodeRwaCommit.run,
      CodeRwaBatch.preview,seen,CodeRwaDecode.stage,abort]

/-- No storage-layout or ledger authorization premise is needed for refusal. -/
theorem rollback (ok : CodeRwaImage.Checked x) (z : Encoding) (auth : Ledger.Admit n)
    (d : Directory n m v) (k : Fin v) (a : Fin n) (slot share nav tick : Nat)
    (bad : Negative op) :
    let out := execute x.file z auth d k a slot share nav tick op
    out = none ∧ out.getD d = d := by
  obtain ⟨r,code,seen,abort,_⟩ := rejected ok z d k a slot bad
  suffices refused : execute x.file z auth d k a slot share nav tick op = none by
    exact ⟨refused,by simp [refused]⟩
  cases op with
  | issue p t =>
    simp only [trace] at seen
    simp [execute,CodeRwaShared.issue,seen,CodeRwaShared.initRow,guard,abort]
  | report | window => exact stopped auth seen abort

end SoraSwap.CodeRwaSigned
