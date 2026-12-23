/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnFrame

/-! The capture quote visits product children in reverse stack order.
Publication walks them in schema order. Both charge once per occurrence.
The quote and transfer share the child's remaining allowance. All
successful arithmetic below is exact under the 64-bit gas bound. -/
namespace SoraSwap.CodeC10ReturnGas
open CodeC10ReturnRecord (lower size limit schemaSize)
open CodeC10DeliverySchema (Kind)

def maximum : Nat := 2^64 - 1

def product (n : Nat) := if n = 1 then 0 else 1
def nodes (ns : List Nat) := product ns.length + ns.length
def stepCost (ns : List Nat) := 32*ns.length + ns.sum
def transfer (ns : List Nat) := 32 + 32 * nodes ns + ns.sum
def capture (schema : Nat) (ns : List Nat) :=
  32 + 8 * ns.length + schema + transfer ns

def required (schema : Nat) (ns : List Nat) := capture schema ns + transfer ns

-- The result table and tuple node are charged before visiting the
-- pointers. Keep the per-node lower-bound test distinct from the
-- exact serialized-length test after capture.
def walk (gas : Nat) : Nat → Nat → List Nat → Option Nat
  | spent,_,[] => some spent
  | spent,bound,n::ns => do
      guard (spent + 32 ≤ gas)
      let next := spent + 32 + n
      let used := bound + 1 + n
      guard (used ≤ limit ∧ next ≤ gas)
      walk gas next used ns

def quote (schema gas : Nat) (ns : List Nat) := do
  let table := 32 + 8 * ns.length
  guard (table ≤ gas)
  let start := table + 32 + schema + 32 * product ns.length
  guard (start ≤ gas)
  walk gas start (40+32) ns.reverse

def copy (ns : List Nat) :=
  let visited := (ns.map fun _ => 1).sum + product ns.length
  visited * 32 + 32 + ns.sum

structure Charges where
  read : Nat
  publish : Nat
  deriving DecidableEq, Repr

def Charges.total (bill : Charges) := bill.read + bill.publish

def calculated (schema : Nat) (ns : List Nat) : Charges := ⟨capture schema ns,transfer ns⟩

def assess (schema gas : Nat) (ns : List Nat) : Option Charges := do
  guard (gas ≤ maximum)
  let read ← quote schema gas ns
  guard (size ns ≤ limit)
  let publish := copy ns
  guard (publish ≤ gas - read)
  return ⟨read,publish⟩

variable {ns : List Nat} {schema gas spent bound read : Nat} {bill : Charges}

theorem visited (room : spent ≤ gas) (fits : bound ≤ limit) :
    walk gas spent bound ns = some read ↔
      bound + ns.length + ns.sum ≤ limit ∧ spent + stepCost ns ≤ gas ∧
      read = spent + stepCost ns := by
  induction ns generalizing spent bound with
  | nil => simp [walk,stepCost,room,fits,eq_comm]
  | cons n ns ih =>
    by_cases ok : bound+1+n ≤ limit ∧ spent+32+n ≤ gas
    · have step : spent+32 ≤ gas := by omega
      simp only [walk,guard,step,ok,and_self,↓reduceIte,bind,pure,Option.bind_some,ih ok.2 ok.1]
      simp only [stepCost,List.length_cons,List.sum_cons]
      omega
    · have miss : walk gas spent bound (n::ns) = none := by
        by_cases step : spent+32 ≤ gas <;>
          simp only [walk,guard,step,ite_eq_right ok,↓reduceIte] <;> rfl
      rw [miss]
      simp only [stepCost,List.length_cons,List.sum_cons,reduceCtorEq,false_iff]
      rintro ⟨enough,more,_⟩
      exact ok ⟨by omega,by omega⟩

theorem quoted :
    quote schema gas ns = some read ↔
      lower ns ≤ limit ∧ capture schema ns ≤ gas ∧ read = capture schema ns := by
  unfold quote
  dsimp only
  by_cases enough : 32 + 8 * ns.length + 32 + schema + 32 * product ns.length ≤ gas
  · have table : 32 + 8 * ns.length ≤ gas := by omega
    simp only [guard,table,enough,↓reduceIte,bind,pure,Option.bind_some]
    rw [visited enough (by decide)]
    simp only [stepCost,List.length_reverse,List.sum_reverse]
    unfold lower capture transfer nodes
    omega
  · have no : ¬capture schema ns ≤ gas := by unfold capture transfer nodes; omega
    simp only [no,and_false,false_and,iff_false]
    by_cases table : 32 + 8 * ns.length ≤ gas <;>
      simp only [guard,table,ite_eq_right enough,↓reduceIte] <;> exact nofun

theorem copied (ns : List Nat) : copy ns = transfer ns := by
  have len : (ns.map fun _ => 1).sum = ns.length := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  simp only [copy,len,transfer,nodes]
  omega

theorem exact :
    assess schema gas ns = some bill ↔
      gas ≤ maximum ∧ size ns ≤ limit ∧ required schema ns ≤ gas ∧
      bill = calculated schema ns := by
  constructor
  · intro ok
    simp only [assess,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,copied] at ok
    obtain ⟨_,g,_,q,_,s,_,p,rfl⟩ := ok
    obtain ⟨_,enough,rfl⟩ := quoted.mp q
    simp [guard] at g s p
    exact ⟨g,s,by unfold required; omega,rfl⟩
  · rintro ⟨g,s,enough,rfl⟩
    unfold required at enough
    have q := (quoted (schema := schema) (gas := gas) (ns := ns)
      (read := capture schema ns)).mpr ⟨(CodeC10ReturnRecord.fits s).2,by omega,rfl⟩
    have p : transfer ns ≤ gas - capture schema ns := by omega
    simp [assess,g,s,q,copied,p,guard,calculated]

theorem short (one : gas < required schema ns) : assess schema gas ns = none := by
  cases h : assess schema gas ns with
  | none => rfl
  | some b => exact False.elim (Nat.not_le_of_lt one (exact.mp h).2.2.1)

theorem amounts (ok : assess schema gas ns = some bill) :
    bill.read = 32 + 8*ns.length + 32 + schema + 32 * nodes ns + ns.sum ∧
    bill.publish = 32 + 32 * nodes ns + ns.sum ∧
    bill.total = 96 + 8*ns.length + schema + 64 * nodes ns + 2*ns.sum ∧
    bill.total ≤ gas ∧ gas ≤ maximum := by
  obtain ⟨g,_,enough,rfl⟩ := exact.mp ok
  simp only [Charges.total,calculated,required,capture,transfer] at enough ⊢
  exact ⟨by omega,trivial,by omega,enough,g⟩

-- Reserved call path. The VM reserves all available gas.
-- The child allowance already excludes the
-- earlier boundary work. Any unspent gas is refunded exactly once.
structure Grant where
  limit : Nat
  before : Nat
  reserved : Nat
  boundary : Nat
  remaining : Nat
  deriving DecidableEq, Repr

def Valid (g : Grant) :=
  0 < g.reserved ∧ g.reserved = g.before ∧ g.before ≤ g.limit ∧ g.limit ≤ maximum ∧
  g.boundary ≤ g.reserved ∧ g.remaining ≤ g.reserved - g.boundary

instance (g : Grant) : Decidable (Valid g) := by unfold Valid; infer_instance

def childSpent (g : Grant) := g.reserved - g.boundary - g.remaining

def actual (g : Grant) (b : Charges) := min maximum (g.boundary + b.read + b.publish + childSpent g)

def refund (g : Grant) (b : Charges) :=
  min g.limit (min maximum ((g.before - g.reserved) + (g.reserved - actual g b)))

theorem paid {g : Grant} (valid : Valid g) (ok : assess schema g.remaining ns = some bill) :
    actual g bill = g.boundary + childSpent g + bill.total ∧ actual g bill ≤ g.reserved ∧
    refund g bill + actual g bill = g.before ∧
    refund g bill = g.before - g.reserved + (g.remaining - bill.total) ∧
    refund g bill ≤ g.limit := by
  obtain ⟨_,_,_,enough,_⟩ := amounts ok
  unfold Valid at valid
  unfold refund actual childSpent
  unfold Charges.total at enough ⊢
  omega

end SoraSwap.CodeC10ReturnGas
