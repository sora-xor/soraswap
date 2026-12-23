/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TargetFlow
import SoraSwap.CodeC10Literals
import SoraSwap.CodeC10Policy
import SoraSwap.CodeDigest

/-!
The C10 call setup loads the binding into r11 five words before SCALL.
The next four words write only r12 through r15. Check the instruction
forms, the canonical pointer envelope and the child's embedded entry.
Addresses chosen from live state and host dispatch remain assumptions.
-/
namespace SoraSwap.CodeC10TargetRows
open CodeFlow (Text edges within)
open CodeC10TargetFlow (Reach)
open CodeC10Control (instruction)
open CodeC10Image (File Root text header raw)
open CodeC10Literals (body literal)
open CodeC10Header (part)
open CodePassage (Site Marks distance bits)
open AssetAccess (Entry)

structure Call where
  site : Site
  index : Nat
  argReg : Nat
  inputs : Nat
  frame : Nat
  outputs : Nat
  ordinal : Nat
  method : String
  address : Nat

structure Group where
  distances : Nat
  labels : Nat
  calls : List Call

def Group.marks (g : Group) : Marks :=
  ⟨g.distances,g.labels,g.calls.map Call.site⟩

def op (f : File) (pc : Nat) := CodeC10Word.decode (raw f pc)

def Setup (f : File) (c : Call) :=
  let pc := c.site.pc
  5 ≤ pc ∧ pc < (text f).size ∧
  op f (pc-5) = some (.literal 0x34 11 c.index) ∧
  op f (pc-4) = some (.immediate 0x20 12 c.argReg 0) ∧
  op f (pc-3) = some (.literal 0x35 13 c.inputs) ∧
  op f (pc-2) = some (.immediate 0x20 14 31 c.frame) ∧
  op f (pc-1) = some (.literal 0x35 15 c.outputs) ∧
  op f pc = some (.syscall 0xa9)

instance (f : File) (c : Call) : Decidable (Setup f c) := by unfold Setup; infer_instance

/-- The value tracked here is the literal index, before pointer relocation.
Unknown instructions or a non-pointer write to r11 discard the index. -/
def update (r : Option Nat) : Option CodeC10Word.Inst → Option Nat
  | some (.literal op d i) => if d = 11 then (if op = 0x34 then some i else none) else r
  | some (.immediate 0x20 d _ _) => if d = 11 then none else r
  | _ => none

def register (f : File) (pc : Nat) (initial : Option Nat) :=
  ([pc-5,pc-4,pc-3,pc-2,pc-1].map (op f)).foldl update initial

theorem selected {f : File} {c : Call} (h : Setup f c) (initial : Option Nat) :
    register f c.site.pc initial = some c.index := by
  obtain ⟨_,_,a,b,d,e,k,_⟩ := h
  simp only [register,List.map_cons,List.map_nil,a,b,d,e,k]
  rfl

def Binding (f : File) (i digest ordinal : Nat) :=
  literal f i 0x010900 CodeBinding.bindingTag 2 ∧ CodeC10Literals.size f i = 78 ∧
  part f.raw (body f i) 1 = 32 ∧ part f.raw (body f i + 32) 1 % 2 = 1 ∧
  part f.raw (body f i + 33) 1 = 4 ∧
  part f.raw (body f i + 1) 32 = digest ∧ part f.raw (body f i + 34) 4 = ordinal

instance (f : File) (i d n : Nat) : Decidable (Binding f i d n) := by
  unfold Binding; infer_instance

def Bound (f child : File) (digest : Nat) (c : Call) :=
  Setup f c ∧ Binding f c.index digest c.ordinal ∧
  (CodeC10Header.entries (header child))[c.ordinal]? = some (c.method,c.address) ∧
  c.site.name = child.owner ++ "." ++ c.method

instance (f child : File) (d : Nat) (c : Call) : Decidable (Bound f child d c) := by
  unfold Bound; infer_instance

def accepted (f child : File) (digest : Nat) (g : Group) :=
  decide (g.calls.map (fun c => c.site.pc)).Nodup &&
  g.calls.all fun c => distance g.marks c.site.pc == 5 && decide (Bound f child digest c)

def walk (t : Text) (goal pc : Nat) : List Nat → Bool
  | [] => pc == goal
  | q :: qs => (edges pc (instruction t pc)).contains q && walk t goal q qs

structure Row where
  index : Nat
  paths : List (Nat × List Nat)

def marked (g : Group) (r : Root) (c : Call) :=
  within c.site.flag (bits g.marks (r.address / 4))

def names (e : Entry) := (CodeDispatch.children e.plan).map Prod.fst

def valid (f : File) (g : Group) (r : Root) (row : Row) (e : Entry) :=
  e.name == f.owner ++ "." ++ r.method &&
  distance g.marks (r.address / 4) == 0 &&
  (g.calls.all fun c => !marked g r c ||
    ((names e).contains c.site.name && row.paths.any fun p =>
      p.1 == c.site.pc && walk (text f) c.site.pc (r.address / 4) p.2)) &&
  (names e).all fun name => g.calls.any fun c => marked g r c && c.site.name == name

def check (f : File) (g : Group) (bundle : List Entry) : List Root → List Row → Bool
  | [], [] => true
  | r :: rs, row :: rows =>
      bundle[row.index]?.any (valid f g r row) && check f g bundle rs rows
  | _, _ => false

structure Compared (f : File) (g : Group) (r : Root) (e : Entry) : Prop where
  named : e.name = f.owner ++ "." ++ r.method
  start : distance g.marks (r.address / 4) = 0
  agrees : ∀ c ∈ g.calls, marked g r c = true →
    c.site.name ∈ names e ∧ Reach (text f) (r.address / 4) c.site.pc
  total : ∀ name ∈ names e, ∃ c ∈ g.calls, marked g r c = true ∧ c.site.name = name

variable {t : Text} {pc goal start : Nat} {path : List Nat} {f : File} {g : Group}
  {r : Root} {row : Row} {e : Entry} {bundle : List Entry} {rs : List Root} {rows : List Row}

theorem reached (h : walk t goal pc path = true) (prior : Reach t start pc) :
    Reach t start goal := by
  induction path generalizing pc with
  | nil =>
    rw [walk,beq_iff_eq] at h
    exact h ▸ prior
  | cons q qs ih =>
    rw [walk,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.2 (.more prior h.1)

theorem compared (ok : valid f g r row e = true) : Compared f g r e := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_,ok.2⟩
  intro c mem yes
  have h := ok.1.2 c mem
  simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,
    List.any_eq_true] at h
  obtain ⟨name,_,_,_,path⟩ := h
  exact ⟨name,reached path .here⟩

theorem checked (ok : check f g bundle rs rows = true) (mem : r ∈ rs) :
    ∃ b ∈ bundle, Compared f g r b := by
  induction rs generalizing rows with
  | nil => contradiction
  | cons a rest ih =>
    cases rows with
    | nil => contradiction
    | cons b bs =>
      rw [check,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | later
      · cases hit : bundle[b.index]? with
        | none => simp [hit] at ok
        | some x => exact ⟨x,List.mem_of_getElem? hit,compared (row := b) (by simpa [hit] using ok.1)⟩
      · exact ih ok.2 later

end SoraSwap.CodeC10TargetRows
