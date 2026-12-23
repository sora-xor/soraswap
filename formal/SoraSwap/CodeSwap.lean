/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOrigins
import SoraSwap.CodeAlias

/-!
Both directions of route_swap_impl. The input transfer, nested pool setup,
call, three-word result load and output transfer form one contiguous path.
The call and the subsequent load use the same one-word return location.
-/
namespace SoraSwap.CodeSwap
open CodeCatalog (Card book)
open CodePolicy (Loaded)
open CodeImage (text File)
open CodePassage (Marks distance History previous)
open CodeOrigin (start stop)
open CodeTargets (Hash Directory Receiver resolve)
open CodeRegisters (prepare symbolic Algebra Bank)
open CodeOrigins (Bound)

def owner := "dlmm.dlmm_router"

def target (base : Bool) :=
  if base then "dlmm.dlmm_pool.swap_exact_in_base" else "dlmm.dlmm_pool.swap_exact_in_quote"

def asset (base : Bool) : String × CodeCatalog.Place :=
  if base then ("BaseAsset",.state 14 13) else ("QuoteAsset",.state 15 13)

def debit (base : Bool) : Card :=
  ⟨owner,"route_swap_impl",if base then 0 else 2,if base then 1577 else 1684,.transfer,18,
    [("trader",.reg 8),("RouterContractAccount",.state 16 1),asset base,("amount_in",.reg 24)]⟩

def credit (base : Bool) : Card :=
  ⟨owner,"route_swap_impl",if base then 1 else 3,if base then 1634 else 1741,.transfer,18,
    [("RouterContractAccount",.state 16 1),("trader",.reg 8),asset (!base),("amount_out",.reg 5)]⟩

def swap (base : Bool) := (debit base).pc + 20

def span (base : Bool) := (List.range 25).foldl (fun acc n =>
  acc ||| (n <<< (5 * ((debit base).pc + n)))) 0

def marks (y : Receiver) : Marks :=
  ⟨span true ||| span false,y.group.labels,y.group.marks.sites⟩

def reload (f : File) (base : Bool) :=
  (prepare f symbolic (start (credit base)) 3).any fun b =>
    decide (b.reg 5 = .load (.add .frame (.number 128)) 0 ∧ b.stores = [] ∧ b.alloc = [])

def host (x : Loaded) (pc id : Nat) :=
  pc < (text x.file).size && CodeFlow.instruction (text x.file) pc == .host id

def both (c : Card) (xs : List Nat) :=
  previous c.pc 15 ++ (previous (stop c) 18 ++ xs)

def through (base : Bool) := (debit base).pc :: both (debit base) []

def stable (x : Loaded) (base : Bool) :=
  (through base).all fun i =>
    let w := CodeFlow.fetch (text x.file) i
    !CodeAlias.writes w 24 && !CodeAlias.writes w 9

def check (x : Loaded) (y : Receiver) (base : Bool) :=
  stable x base && host x (debit base).pc 0x2c && host x (credit base).pc 0x2c && host x (swap base) 0xa9 &&
  distance (marks y) (start (credit base)) == 24 &&
  distance y.group.marks (swap base) == 19 && reload x.file base &&
  y.group.calls.all fun k => k.site.pc != swap base ||
    (k.site.name == target base && k.shape.offset == 128 && k.shape.outputs == 1)

def scan (x : Loaded) (dir : Directory) :=
  (dir x.file).any fun y =>
    CodePassage.check (text x.file) (marks y) 14 &&
    (x.directory.all fun r => distance (marks y) (r.address / 4) == 0) &&
    check x y true && check x y false

def Valid (files : List Loaded) (dir : Directory) :=
  files.all fun x => x.file.owner != owner || scan x dir

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {hash : Hash}
  {dir : Directory} {x : Loaded} {base : Bool} {y : Receiver}
  {rs : CodePhysical.Index} {counts : List Nat} {α : Type} {f : File}

/-- The post-call load is interpreted with a new memory, so the load may
    observe a value which did not exist at call preparation time. -/
def ResultLoad (f : File) (base : Bool) :=
  ∀ (α : Type) (a : Algebra α), ∃ b, prepare f a (start (credit base)) 3 = some b ∧
    b.reg 5 = a.load (a.add a.frame (a.number 128)) 0 ∧ b.stores = [] ∧ b.alloc = []

theorem loaded (h : reload f base = true) : ResultLoad f base := by
  intro β a
  cases p : prepare f symbolic (start (credit base)) 3 with
  | none => simp [reload,p] at h
  | some s =>
    simp [reload,p] at h
    exact ⟨_,CodeRegisters.prepared a p,by simp [CodeRegisters.interpret,h.1,CodeRegisters.eval],
      by simp [CodeRegisters.interpret,h.2.1],by simp [CodeRegisters.interpret,h.2.2]⟩

def Setup (f : File) (base : Bool) :=
  ∀ (α : Type) (a : Algebra α), ∃ b, prepare f a (swap base) 19 = some b ∧
    b.reg 14 = a.add a.frame (a.number 128) ∧ b.reg 15 = a.number 1 ∧
    b.stores.map CodeRegisters.Store.value = [a.external 24,a.external 9]

def Path (x : Loaded) (base : Bool) :=
  ∀ r ∈ x.directory, ∀ stack prior,
    History (text x.file) (r.address / 4) ⟨(credit base).pc,stack⟩ prior →
    ∃ before saved middle, prior = both (credit base)
      (previous (start (credit base)) 24 ++ both (debit base) before) ∧
      History (text x.file) (r.address / 4) ⟨start (debit base),saved⟩ before ∧
      History (text x.file) (r.address / 4) ⟨start (credit base),middle⟩
        (previous (start (credit base)) 24 ++ both (debit base) before)

structure Route (x : Loaded) (hash : Hash) (dir : Directory) (base : Bool) : Prop where
  debitBound : Bound x (debit base)
  creditBound : Bound x (credit base)
  intact : stable x base = true
  path : Path x base
  call : CodePhysical.Has x (swap base) 0xa9
  resolved : resolve hash dir x.file (swap base) = some (target base)
  args : Setup x.file base
  result : ResultLoad x.file base

theorem path (a : Bound x (debit base)) (b : Bound x (credit base))
    (control : CodePassage.Checked (text x.file) (marks y))
    (roots : ∀ r ∈ x.directory, distance (marks y) (r.address / 4) = 0)
    (dist : distance (marks y) (start (credit base)) = 24) : Path x base := by
  intro r root stack prior run
  obtain ⟨_,mid,s,cut,h⟩ := b.history _ root _ prior rfl run
  have safe := CodePassage.bounded control (x.proof.all r root).2.2.1
  have bridge := (CodePassage.straight control safe (roots _ root) h).1
  change CodePassage.Sequential _ _ (start (credit base))
    (distance (marks y) (start (credit base))) mid at bridge
  rw [dist] at bridge
  obtain ⟨first,t,eq,_,old⟩ := bridge
  have loc : start (credit base) - 24 = (debit base).pc := by cases base <;> rfl
  rw [loc] at old
  obtain ⟨_,before,saved,pre,history⟩ := a.history _ root _ first rfl old
  rw [eq,pre] at h
  exact ⟨before,saved,s,by rw [cut,eq,pre]; rfl,history,h⟩

theorem site (ok : CodeOrigins.Result files bundle hash dir) (mem : x ∈ files)
    (who : x.file.owner = owner) {c : Card} (inside : c ∈ book) (name : c.owner = owner)
    (hit : host x c.pc 0x2c = true) : Bound x c := by
  simp [host] at hit
  obtain ⟨k,bound,eq,_⟩ := ok.direct x mem c.pc .transfer ⟨hit.1,hit.2,by decide⟩
  have pair := CodeEntry.member.mp bound.member
  have e := CodeOrigins.address pair.1 inside (pair.2.trans (who.trans name.symm)) eq
  exact e ▸ bound

theorem route (ok : CodeOrigins.Result files bundle hash dir)
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (mem : x ∈ files) (who : x.file.owner = owner) (selected : dir x.file = some y)
    (control : CodePassage.Checked (text x.file) (marks y))
    (roots : ∀ r ∈ x.directory, distance (marks y) (r.address / 4) = 0)
    (h : check x y base = true) : Route x hash dir base := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨intact,left⟩,right⟩,hosted⟩,dist⟩,size⟩,read⟩,calls⟩ := h
  have a : Bound x (debit base) := site ok mem who (by cases base <;> decide) rfl left
  have b : Bound x (credit base) := site ok mem who (by cases base <;> decide) rfl right
  simp [host] at hosted
  have call : CodePhysical.Has x (swap base) 0xa9 := ⟨hosted.1,hosted.2,by decide⟩
  obtain ⟨z,k,link,member,loc,accepted⟩ := physical.calls _ mem _ call
  obtain rfl := Option.some.inj (link.selected.symm.trans selected)
  have claim := calls k member
  simp [loc] at claim
  obtain ⟨⟨targetEq,offset⟩,outputs⟩ := claim
  refine ⟨a,b,intact,path a b control roots dist,call,?_,?_,loaded read⟩
  · simpa only [loc,targetEq] using CodeTargets.resolved link member
  · obtain ⟨rule,found,_,ready,_⟩ := accepted.protectedCall
    rw [who,targetEq] at found
    have expected : rule = ⟨"PoolContract",[.reg 24,.reg 9]⟩ := by
      cases base <;> exact Option.some.inj found.symm
    subst rule
    intro β alg
    obtain ⟨s,ran,setup,_⟩ := ready β alg
    rw [loc,size] at ran
    have args := setup.operands
    refine ⟨s,ran,?_,?_,setup.arguments⟩
    · simpa [CodeOperands.dest,offset] using args.2.2.2.2.1
    · simpa [outputs] using args.2.2.2.2.2.1

def All (files : List Loaded) (hash : Hash) (dir : Directory) :=
  ∀ x ∈ files, x.file.owner = owner → ∀ base, Route x hash dir base

theorem verified (ok : CodeOrigins.Result files bundle hash dir)
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (h : Valid files dir = true) : All files hash dir := by
  intro z mem name side
  have test := List.all_eq_true.mp h z mem
  simp only [name,bne_self_eq_false,Bool.false_or] at test
  cases e : dir z.file with
  | none => simp [scan,e] at test
  | some receiver =>
    simp only [scan,e,Option.any_some,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at test
    exact route ok physical mem name e (CodePassage.checked test.1.1.1) test.1.1.2
      (by cases side; exact test.2; exact test.1.2)

end SoraSwap.CodeSwap
