/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Helper
import SoraSwap.StateLayout

/-!
Two transfer-helper arguments are computed after capturing the table.
Follow the success paths through the box stores, tests and reloads.
Memory contains words indexed by byte address. The caller interprets
the host services, including fresh allocation and the quantity status.
This does not classify executions on the other branch of either test.
-/
namespace SoraSwap.CodeC10Computed
open CodeCatalog (Card)
open CodeC10Catalog (book)
open CodeC10Image (text File Root)
open CodeC10Policy (Loaded)
open CodeC10Literals (mapName schema)
open CodeFlow (fetch)
open CodeSelection (Algebra)

inductive Kind where
  | margin
  | perps
  deriving DecidableEq

def card : Kind → Card
  | .margin =>
    ⟨"margin.portfolio_margin","move_market_collateral",0,2042,.transfer,7,
      [("source",.reg 23),("destination",.reg 9),("collateral_asset",.load 20 8),("amount",.reg 8)]⟩
  | .perps =>
    ⟨"perps.perps_engine","move_asset_if_needed",0,8812,.transfer,6,
      [("from",.reg 24),("to",.reg 23),("asset",.reg 9),("checked_quantity(amount)",.reg 7)]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem catalog :
    ((book.filter CodeC10Helper.helper).filter fun c => !(CodeC10Helper.pending c).isEmpty) =
      [card .margin, card .perps] ∧
    CodeC10Helper.params (card .margin) = ["market_id","source","destination","amount"] ∧
    CodeC10Helper.params (card .perps) = ["from","to","asset","amount"] ∧
    (⟨"MarketCollateralAsset",some .name,.scalar .asset⟩ : StateLayout.Field) ∈
      StateLayout.fields (card .margin).owner := by
  decide +kernel

theorem listed (k : Kind) : card k ∈ book := by
  have mem : card k ∈ ((book.filter CodeC10Helper.helper).filter
      fun c => !(CodeC10Helper.pending c).isEmpty) := by
    rw [catalog.1]
    cases k <;> simp
  exact (List.mem_filter.mp (List.mem_filter.mp mem).1).1

/-- The path builder consumes a Name, a Name key schema and an AssetId value schema. -/
def collateral (f : File) :=
  mapName f 24 "MarketCollateralAsset" ∧ schema f 0 12 ∧ schema f 25 8

instance (f : File) : Decidable (collateral f) := by unfold collateral; infer_instance

def capture : Kind → Nat | .margin => 1967 | .perps => 8739
def beginAt : Kind → Nat | .margin => 1993 | .perps => 8767
def cold : Kind → List (Nat × Nat) | .margin => [(2057,2070)] | .perps => []

/-- Both BEQ instructions fall through on a successful computation. -/
def pcs : Kind → List Nat
  | .margin => List.range' 1993 27
  | .perps => List.range' 8767 24

def operations : Kind → List CodeC10Word.Inst
  | .margin =>
    [.store 24 31 72, .literal 0x34 10 0, .immediate 0x20 11 31 72,
     .immediate 0x20 12 0 1, .syscall 0x10035, .immediate 0x20 11 10 0,
     .literal 0x34 10 24, .syscall 0x56, .syscall 0x50,
     .immediate 0x20 7 10 0, .immediate 0x20 22 0 0, .three 0xf 20 7 22,
     .branch 0x40 20 0 66, .immediate 0x20 11 7 0, .literal 0x34 10 25,
     .syscall 0x10036, .immediate 0x30 7 10 8, .immediate 0x20 6 0 16,
     .immediate 0x20 10 6 0, .syscall 0xf0, .immediate 0x20 22 10 0,
     .immediate 0x20 20 0 1, .store 20 22 0, .store 7 22 8,
     .immediate 0x20 20 22 0, .immediate 0x30 22 20 0, .branch 0x40 22 0 60]
  | .perps =>
    [.immediate 0x20 10 8 0, .syscall 0xe0, .immediate 0x20 11 0 0,
     .immediate 0x20 12 0 0, .immediate 0x20 13 0 0, .immediate 0x20 14 0 1,
     .syscall 0x10140, .immediate 0x20 7 10 0, .immediate 0x20 8 11 0,
     .immediate 0x20 22 0 0, .three 0xe 21 8 22, .branch 0x40 21 0 49,
     .immediate 0x20 6 0 16, .immediate 0x20 10 6 0, .syscall 0xf0,
     .immediate 0x20 22 10 0, .immediate 0x20 21 0 1, .store 21 22 0,
     .store 7 22 8, .immediate 0x20 21 22 0, .immediate 0x30 22 21 0,
     .branch 0x40 22 0 48, .immediate 0x30 22 21 8, .immediate 0x20 7 22 0]

def words (k : Kind) := (operations k).map CodeC10Word.encode

theorem decoded (k : Kind) :
    (words k).mapM CodeC10Word.decode = some (operations k) := by
  cases k <;> decide +kernel

def raw (f : File) (k : Kind) := (pcs k).map (fetch (text f))

def check (x : Loaded) (k : Kind) :=
  CodeC10Carry.check x (capture k) (beginAt k) 4 (CodeC10Carry.loaded 4) (cold k) &&
  (k != .margin || decide (collateral x.file)) &&
  raw x.file k == words k &&
  CodeC10Steps.walk (text x.file) (CodeC10Origin.start (card k)) (beginAt k) []
    ((pcs k).tail ++ [CodeC10Origin.start (card k)])

def scan (x : Loaded) :=
  [Kind.margin,.perps].all fun k => x.file.owner != (card k).owner || check x k

structure Verified (x : Loaded) (k : Kind) : Prop where
  carry : CodeC10Carry.Verified x (capture k) (beginAt k) 4 (CodeC10Carry.loaded 4)
  literal : k = .margin → collateral x.file
  code : raw x.file k = words k
  walk : CodeC10Steps.Visit (text x.file) (beginAt k) (CodeC10Origin.start (card k))

def All (files : List Loaded) :=
  ∀ x ∈ files, ∀ k, x.file.owner = (card k).owner → Verified x k

variable {x : Loaded} {k : Kind} {files : List Loaded}

theorem verified (ok : files.all scan = true) : All files := by
  intro y mem kind owned
  have found : kind ∈ [Kind.margin,.perps] := by cases kind <;> simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok y mem) kind found
  have h : check y kind = true := by simpa [owned] using h
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨copied,key⟩,code⟩,walk⟩ := h
  refine ⟨CodeC10Carry.verified copied,?_,code,CodeC10Steps.visited walk .initial⟩
  intro eq
  simpa [eq] using key

def Covered (files : List Loaded) :=
  ∀ k, ∃ x ∈ files, x.file.owner = (card k).owner ∧ Verified x k

theorem covered (writers : CodeC10Entry.Verified files) (proof : All files) : Covered files := by
  intro k
  obtain ⟨x,mem,eq⟩ := writers.total (card k) (listed k)
  exact ⟨x,mem,eq.symm,proof x mem k eq.symm⟩

structure Host where
  literal : Nat → Nat
  encode : Nat → Nat → Nat → Nat
  path : Nat → Nat → Nat
  read : Nat → Nat
  unpack : Nat → Nat → Nat
  publish : Nat → Nat
  convert : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  allocate : Nat → Nat

abbrev Memory := Nat → Nat

structure State where
  reg : Nat → Nat
  mem : Memory
  tests : List Nat
  valid : Bool

def initial (r : Nat → Nat) (m : Memory) : State :=
  ⟨fun i => if i = 0 then 0 else r i,m,[],true⟩

def State.set (s : State) (r v : Nat) := {s with reg := fun i => if i = r then v else s.reg i}

def write (m : Memory) (address value : Nat) : Memory :=
  fun i => if i = address then value else m i

/-- Only the actual fragment's nonnegative offsets, one-word encoding,
    and BEQ against zero are interpreted. Track the words required to be
    nonzero for fallthrough, newest first. Addresses use natural-number
    arithmetic and the host supplies successful reads and allocations. -/
def step (h : Host) (s : State) (ins : CodeC10Word.Inst) : State :=
  let r := s.reg
  let bad := {s with valid := false}
  match ins with
  | .immediate op d a n =>
    if n < 0 then bad
    else if op = 0x20 then s.set d (r a + n.toNat)
    else if op = 0x30 then s.set d (s.mem (r a + n.toNat))
    else bad
  | .store v a n =>
    if n < 0 then bad else {s with mem := write s.mem (r a + n.toNat) (r v)}
  | .literal op d i => if op = 0x34 then s.set d (h.literal i) else bad
  | .three op d a b =>
    if op = 0x0e then s.set d (if r a = r b then 1 else 0)
    else if op = 0x0f then s.set d (if r a = r b then 0 else 1)
    else bad
  | .branch op d z _ =>
    if op = 0x40 ∧ z = 0 then {s with tests := r d :: s.tests} else bad
  | .syscall id =>
    if id = 0x10035 then s.set 10 (h.encode (r 10) (s.mem (r 11)) (r 12))
    else if id = 0x56 then s.set 10 (h.path (r 10) (r 11))
    else if id = 0x50 then s.set 10 (h.read (r 10))
    else if id = 0x10036 then s.set 10 (h.unpack (r 10) (r 11))
    else if id = 0xf0 then s.set 10 (h.allocate (r 10))
    else if id = 0xe0 then s.set 10 (h.publish (r 10))
    else if id = 0x10140 then
      let out := h.convert (r 10) (r 11) (r 12) (r 13) (r 14)
      (s.set 10 out.1).set 11 out.2
    else bad
  | _ => bad

def record (h : Host) (key : Nat) :=
  h.read (h.path (h.literal 24) (h.encode (h.literal 0) key 1))

def market (h : Host) (m : Memory) (frame key : Nat) :=
  write m (frame + 72) key (h.unpack (h.literal 25) (record h key) + 8)

def quantity (h : Host) (amount : Nat) := h.convert (h.publish amount) 0 0 0 1

def execute (f : File) (k : Kind) (h : Host) (r : Nat → Nat) (m : Memory) :=
  match (raw f k).mapM CodeC10Word.decode with
  | some code => code.foldl (step h) (initial r m)
  | none => {initial r m with valid := false}

def success (s : State) := s.valid = true ∧ 0 ∉ s.tests

variable (h : Host) (r : Nat → Nat) (m : Memory)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem margin (ok : Verified x .margin) :
    let s := execute x.file .margin h r m
    (success s ↔ record h (r 24) ≠ 0) ∧
    s.reg 23 = r 23 ∧ s.reg 9 = r 9 ∧
    s.mem (s.reg 20 + 8) = market h m (r 31) (r 24) ∧ s.reg 8 = r 8 := by
  unfold execute
  rw [ok.code,decoded]
  let a := write m (r 31 + 72) (r 24)
  let key := a (r 31 + 72)
  let value := a (h.unpack (h.literal 25) (record h key) + 8)
  change ((true = true ∧ 0 ∉
    [write (write _ (h.allocate 16) 1) (h.allocate 16 + 8) _ (h.allocate 16),
      if record h key = 0 then 0 else 1]) ↔ _) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,rfl,rfl,?_,rfl⟩
  · simp [write,key,a]
  · change write _ (h.allocate 16 + 8) value (h.allocate 16 + 8) = _
    simp [value,key,a,write,market]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem perps (ok : Verified x .perps) :
    let s := execute x.file .perps h r m
    (success s ↔ (quantity h (r 8)).2 = 0) ∧
    s.reg 24 = r 24 ∧ s.reg 23 = r 23 ∧ s.reg 9 = r 9 ∧
    s.reg 7 = (quantity h (r 8)).1 := by
  unfold execute
  rw [ok.code,decoded]
  change ((true = true ∧ 0 ∉
    [write (write _ (h.allocate 16) 1) (h.allocate 16 + 8) _ (h.allocate 16),
      if (quantity h (r 8)).2 = 0 then 1 else 0]) ↔ _) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,rfl,rfl,rfl,?_⟩
  · simp [write]
  · change write _ (h.allocate 16 + 8) (quantity h (r 8)).1 (h.allocate 16 + 8) = _
    simp [write]

attribute [local irreducible] execute

def selection (a : Algebra Nat) (s : State) : Algebra Nat :=
  {a with reg := s.reg, load := fun p i => s.mem (p+i), zero := 0}

def ready (h : Host) (r : Nat → Nat) : Kind → Prop
  | .margin => record h (r 24) ≠ 0
  | .perps => (quantity h (r 8)).2 = 0

def arguments (a : Algebra Nat) (h : Host) (m : Memory) (frame : Nat) (k : Kind) :=
  let slot := fun off => a.load (a.reg 10) off
  match k with
  | .margin => [slot 8,slot 16,market h m frame (slot 0),slot 24,0]
  | .perps => [slot 0,slot 8,slot 16,(quantity h (slot 24)).1,0]

theorem selected (ok : Verified x k) (h : Host) (r : Nat → Nat) (m : Memory) (a : Algebra Nat)
    (slots : ∀ p ∈ CodeC10Carry.loaded 4, r p.1 = a.load (a.reg 10) (8*p.2)) :
    let s := execute x.file k h r m
    (success s ↔ ready h r k) ∧
    CodeDelivery.values (card k) (selection a s) = arguments a h m (r 31) k := by
  have slot0 : r 24 = a.load (a.reg 10) 0 := slots (24,0) (by decide)
  have slot1 : r 23 = a.load (a.reg 10) 8 := slots (23,1) (by decide)
  have slot2 : r 9 = a.load (a.reg 10) 16 := slots (9,2) (by decide)
  have slot3 : r 8 = a.load (a.reg 10) 24 := slots (8,3) (by decide)
  cases k with
  | margin =>
    obtain ⟨guard,src,dst,asset,amount⟩ := margin h r m ok
    refine ⟨guard,?_⟩
    let s := execute x.file .margin h r m
    change [s.reg 23,s.reg 9,s.mem (s.reg 20 + 8),s.reg 8,0] = _
    unfold s
    rw [src,dst,asset,amount,slot0,slot1,slot2,slot3]
    rfl
  | perps =>
    obtain ⟨guard,src,dst,asset,amount⟩ := perps h r m ok
    refine ⟨guard,?_⟩
    let s := execute x.file .perps h r m
    change [s.reg 24,s.reg 23,s.reg 9,s.reg 7,0] = _
    unfold s
    rw [src,dst,asset,amount,slot0,slot1,slot2,slot3]
    rfl

/-- From any history to the start of computation, replay the checked
    success branch, then the selection and publication windows. The log
    records words before publication. The first equivalence describes
    exactly when both successful branches agree with their tests. -/
theorem published (ok : Verified x k) (writers : CodeC10Entry.Verified files)
    (member : x ∈ files) (owner : x.file.owner = (card k).owner)
    {root : Root} {stack prior : List Nat} (mem : root ∈ x.directory)
    (path : CodeC10TargetFlow.History (text x.file) (root.address / 4) ⟨beginAt k,stack⟩ prior) :
    ∃ before saved tail, CodeC10TargetFlow.History (text x.file) (root.address / 4)
      ⟨capture k,saved⟩ before ∧
    prior = tail ++ (CodePassage.previous (capture k + 5) 5 ++ before) ∧
    ∀ a : Algebra Nat, ∃ loaded,
      CodeC10Selection.run x.file a (CodeSelection.initial a) (CodeC10Carry.front (capture k) 4) =
        some loaded ∧
      ∀ (change : CodeC10Carry.Changes Nat) (h : Host) (m : Memory) (pub : CodePublish.Primitives Nat),
        let r := CodeC10Carry.replay (text x.file) change loaded tail
        let s := execute x.file k h r m
        (success s ↔ ready h r k) ∧
        (success s → ∃ bank out,
          CodeC10Selection.prepare x.file (selection a s) (CodeC10Origin.stop (card k)) (card k).count =
            some bank ∧
          CodeC10Publish.run pub bank (CodeC10Publish.words x.file (card k).pc 44) = some out ∧
          out.log = arguments a h m (r 31) k ∧
          CodeC10Publish.Delivered 44 pub bank out) := by
  obtain ⟨before,saved,tail,history,split,_,copy⟩ := ok.carry.trace root mem stack prior path
  refine ⟨before,saved,tail,history,split,?_⟩
  intro a
  obtain ⟨loaded,ran,_,kept⟩ := copy Nat a
  refine ⟨loaded,ran,?_⟩
  intro change h m pub r s
  have result := selected ok h r m a (kept change)
  refine ⟨result.1,fun _ => ?_⟩
  obtain ⟨_,verified⟩ := CodeC10Entry.find writers.checked member
  obtain ⟨operands,packet,_⟩ := verified.operands (card k)
    (CodeC10Entry.member.mpr ⟨listed k,owner.symm⟩)
  obtain ⟨bank,out,setup,_,released,log,delivered⟩ :=
    CodeC10Origin.delivered operands packet (selection a s) pub
  have transfer : CodePolicy.number (card k).op = 44 := by cases k <;> rfl
  rw [transfer] at released delivered
  exact ⟨bank,out,setup,released,log.trans result.2,delivered⟩

end SoraSwap.CodeC10Computed
