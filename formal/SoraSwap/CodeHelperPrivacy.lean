/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeComputed
import SoraSwap.CodeExchange

/-!
Factor the computed helper observation through the captured arguments
and, for a present margin record, one collateral word. The observation
includes whether the modeled tests accept this success path. Failure
does not describe what the alternative block does.
-/
namespace SoraSwap.CodeHelperPrivacy
open CodeComputed (Host Memory Kind card record quantity market write beginAt capture
  Verified execute arguments selected success selection ready)
open CodePolicy (Loaded)
open CodeDelivery (Preserves observe)
open CodeSelection (Algebra)
open CodeImage (text Root)
open CodePassage (History previous)

structure Table where
  first : Nat
  second : Nat
  third : Nat
  fourth : Nat
  deriving DecidableEq

def table (a : Algebra Nat) : Table :=
  let field := a.load (a.reg 10)
  ⟨field 0,field 8,field 16,field 24⟩

def address (h : Host) (key : Nat) :=
  h.unpack (h.literal 34) (record h key) + 8

def field (k : Kind) (h : Host) (a : Algebra Nat) (m : Memory) : Option Nat :=
  if k = .margin ∧ record h (table a).first ≠ 0 then
    some (m (address h (table a).first))
  else none

def separate (k : Kind) (h : Host) (a : Algebra Nat) (r : Nat → Nat) :=
  k = .margin → record h (table a).first ≠ 0 → address h (table a).first ≠ r 31 + 72

def predict (h : Host) (t : Table) (asset : Option Nat) : Kind → Option (List Nat)
  | .margin => asset.map fun id => [t.second,t.third,id,t.fourth,0]
  | .perps =>
    let q := quantity h t.fourth
    if q.2 = 0 then some [t.first,t.second,t.third,q.1,0] else none

variable {β : Type} {x : Loaded} {k : Kind} {a : Algebra Nat} {h : Host}
  {r : Nat → Nat} {m : Memory} {v : Nat → β} {pub : CodePublish.Primitives Nat}

def result (x : Loaded) (k : Kind) (h : Host) (a : Algebra Nat) (r : Nat → Nat)
    (m : Memory) (pub : CodePublish.Primitives Nat) (v : Nat → β) :=
  let s := execute x.file k h r m
  if s.valid && !s.tests.contains 0 then observe x.file (card k) (selection a s) pub v
  else none

theorem payment (site : CodeOrigins.Bound x (card k)) (b : Algebra Nat)
    (keep : Preserves (card k) b pub v) :
    observe x.file (card k) b pub v = some ((CodeDelivery.values (card k) b).map v) := by
  exact CodeExchange.transfer site (by cases k <;> rfl) keep

def captured (r : Nat → Nat) (a : Algebra Nat) :=
  ∀ p ∈ CodeCarry.loaded 4, r p.1 = a.load (a.reg 10) (8*p.2)

theorem guard (slots : captured r a) (k : Kind) :
    ready h r k ↔ (predict h (table a) (field k h a m) k).isSome = true := by
  have key : r 24 = (table a).first := slots (24,0) (by decide)
  have amount : r 8 = (table a).fourth := slots (8,3) (by decide)
  cases k with
  | margin =>
    by_cases present : record h (table a).first = 0 <;> simp [ready,key,predict,field,present]
  | perps =>
    by_cases ok : (quantity h (table a).fourth).2 = 0 <;> simp [ready,amount,predict,ok]

theorem allowed (slots : captured r a) (fresh : separate k h a r) (ok : ready h r k) :
    predict h (table a) (field k h a m) k = some (arguments a h m (r 31) k) := by
  cases k with
  | margin =>
    have key : r 24 = (table a).first := slots (24,0) (by decide)
    rw [ready,key] at ok
    have slot := fresh rfl ok
    simp only [predict,field,ok,ne_eq,not_false_eq_true,and_self,↓reduceIte,Option.map_some]
    simp only [address,table] at slot
    simp only [arguments,market,write,table,address,ite_eq_right slot]
  | perps =>
    have amount : r 8 = (table a).fourth := slots (8,3) (by decide)
    rw [ready,amount] at ok
    rw [predict,ite_eq_left ok]
    rfl

theorem exact (ok : Verified x k) (site : CodeOrigins.Bound x (card k))
    (slots : captured r a) (fresh : separate k h a r)
    (keep : success (execute x.file k h r m) →
      Preserves (card k) (selection a (execute x.file k h r m)) pub v) :
    result x k h a r m pub v =
      (predict h (table a) (field k h a m) k).map (List.map v) := by
  obtain ⟨passed,values⟩ := selected ok h r m a slots
  unfold result
  dsimp only
  split
  · rename_i tests
    have accepted : success (execute x.file k h r m) := by simpa [success] using tests
    rw [payment site _ (keep accepted),values,allowed slots fresh (passed.mp accepted)]
    rfl
  · rename_i tests
    have rejected : ¬ success (execute x.file k h r m) := by simpa [success] using tests
    have empty := mt (passed.trans (guard (m := m) slots k)).mpr rejected
    cases e : predict h (table a) (field k h a m) k <;> simp [e] at empty ⊢

/-- Cut an actual history at the load table. Only the four captured
    words and the selected field are used by the predictor. -/
theorem history (ok : Verified x k) (site : CodeOrigins.Bound x (card k))
    {root : Root} {stack prior : List Nat} (entry : root ∈ x.directory)
    (path : History (text x.file) (root.address / 4) ⟨beginAt k,stack⟩ prior) :
    ∃ before saved tail, History (text x.file) (root.address / 4) ⟨capture k,saved⟩ before ∧
      prior = tail ++ (previous (capture k + 5) 5 ++ before) ∧
      ∀ a : Algebra Nat, ∃ loaded,
        CodeSelection.run x.file a (CodeSelection.initial a) (CodeCarry.front (capture k) 4) =
          some loaded ∧
        ∀ (change : CodeCarry.Changes Nat) (h : Host) (m : Memory)
          (pub : CodePublish.Primitives Nat) (β : Type) (v : Nat → β),
          let r := CodeCarry.replay (text x.file) change loaded tail
          separate k h a r →
          (success (execute x.file k h r m) →
            Preserves (card k) (selection a (execute x.file k h r m)) pub v) →
          result x k h a r m pub v =
            (predict h (table a) (field k h a m) k).map (List.map v) := by
  obtain ⟨before,saved,tail,earlier,split,_,carried⟩ := ok.carry.trace root entry stack prior path
  refine ⟨before,saved,tail,earlier,split,?_⟩
  intro input
  obtain ⟨loaded,ran,_,held⟩ := carried Nat input
  exact ⟨loaded,ran,fun change _ _ _ _ _ => exact ok site (held change)⟩

structure Trial where
  input : Algebra Nat
  regs : Nat → Nat
  mem : Memory
  publish : CodePublish.Primitives Nat

def admitted (x : Loaded) (k : Kind) (h : Host) (v : Nat → β) (run : Trial) :=
  captured run.regs run.input ∧ separate k h run.input run.regs ∧
  (success (execute x.file k h run.regs run.mem) →
    Preserves (card k) (selection run.input (execute x.file k h run.regs run.mem)) run.publish v)

def projection (k : Kind) (h : Host) (run : Trial) :=
  (table run.input,field k h run.input run.mem)

def observation (x : Loaded) (k : Kind) (h : Host) (v : Nat → β) (run : Trial) :=
  result x k h run.input run.regs run.mem run.publish v

/-- Changing a key or any other private data cannot affect this
    observation when the host functions, interpretation, captured
    argument values and retrieved collateral word stay fixed. -/
theorem independent {Secret : Type} (ok : Verified x k) (site : CodeOrigins.Bound x (card k))
    (runs : Secret → Trial) (valid : ∀ key, admitted x k h v (runs key))
    (same : ∀ i j, projection k h (runs i) = projection k h (runs j)) :
    ∀ i j, observation x k h v (runs i) = observation x k h v (runs j) := by
  intro i j
  have a := valid i
  have b := valid j
  obtain ⟨t,asset⟩ := Prod.mk.inj (same i j)
  unfold observation
  rw [exact ok site a.1 a.2.1 a.2.2,exact ok site b.1 b.2.1 b.2.2,t,asset]

end SoraSwap.CodeHelperPrivacy
