/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOrigins
import SoraSwap.StateLayout

/-!
Two transfer-helper arguments are computed after capturing the table.
Follow the success paths through the box stores, tests and reloads.
Memory contains words indexed by byte address. The caller interprets
the host services, including fresh allocation and the quantity status.
This does not classify executions on the other branch of either test.
-/
namespace SoraSwap.CodeComputed
open CodeCatalog (Card book)
open CodeImage (text File)
open CodePolicy (Loaded)
open CodeBinding (Within kind start size data body contents payload)
open CodeHeader (part)
open CodeFlow (fetch)
open CodeSelection (Algebra)

inductive Kind where
  | margin
  | perps
  deriving DecidableEq

def card : Kind → Card
  | .margin =>
    ⟨"margin.portfolio_margin","move_market_collateral",0,2182,.transfer,7,
      [("source",.reg 23),("destination",.reg 9),("collateral_asset",.load 20 8),("amount",.reg 8)]⟩
  | .perps =>
    ⟨"perps.perps_engine","move_asset_if_needed",0,9220,.transfer,6,
      [("from",.reg 24),("to",.reg 23),("asset",.reg 9),("checked_quantity(amount)",.reg 7)]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem catalog :
    ((book.filter CodeHelper.helper).filter fun c => !(CodeHelper.pending c).isEmpty) =
      [card .margin, card .perps] ∧
    CodeHelper.params (card .margin) = ["market_id","source","destination","amount"] ∧
    CodeHelper.params (card .perps) = ["from","to","asset","amount"] ∧
    (⟨"MarketCollateralAsset",some .name,.scalar .asset⟩ : StateLayout.Field) ∈
      StateLayout.fields (card .margin).owner := by
  decide +kernel

/-- The path builder takes a Name literal in slot 33, not a path literal. -/
def collateral (f : File) :=
  Within f 33 ∧ kind f 33 = 0 ∧ size f 33 = 62 ∧
  part f.raw (start f 33) 6 = 0x010300 ∧ part f.raw (start f 33 + 6) 1 = 62 ∧
  part f.raw (data f 33) 23 = 0xb9a55edcd76073bc675b9ed2f46b3ab700003054524e ∧
  part f.raw (data f 33 + 23) 8 = 22 ∧ part f.raw (data f 33 + 39) 1 = 2 ∧
  part f.raw (data f 33 + 31) 8 = (NoritoChecksum.crc (contents f 33)).toNat ∧
  part f.raw (data f 33 + 62) 32 = NoritoChecksum.read (PayloadHash.signing (payload f 33)) ∧
  part f.raw (body f 33) 1 = 21 ∧
  (CodeHeader.chars 21 (part f.raw (body f 33 + 1) 21)).map String.ofList =
    some "MarketCollateralAsset" ∧ CodeOrigin.schema f 0 12 ∧ CodeOrigin.schema f 34 8

instance (f : File) : Decidable (collateral f) := by unfold collateral; infer_instance

def capture : Kind → Nat | .margin => 2104 | .perps => 9143
def beginAt : Kind → Nat | .margin => 2131 | .perps => 9173
def cold : Kind → List (Nat × Nat) | .margin => [(2197,2210)] | .perps => []

/-- Both BNE instructions are taken. Validate the concrete edges as well as the words. -/
def pcs : Kind → List Nat
  | .margin => List.range' 2131 13 ++ List.range' 2145 14
  | .perps => List.range' 9173 12 ++ List.range' 9186 10 ++ [9197,9198]

def words : Kind → List Nat
  | .margin =>
    [0x311f1848,0x340a0000,0x200b1f48,0x200c0001,0x62010035,0x200b0a00,0x340a0021,
     0x60000056,0x60000050,0x20070a00,0x20160000,0x0f140716,0x41140002,0x200b0700,
     0x340a0022,0x62010036,0x30070a08,0x20060010,0x200a0600,0x600000f0,0x20160a00,
     0x20140001,0x31161400,0x31160708,0x20141600,0x30161400,0x41160002]
  | .perps =>
    [0x200a0800,0x600000e0,0x200b0000,0x200c0000,0x200d0000,0x200e0001,0x62010140,
     0x20070a00,0x20080b00,0x20160000,0x0e150816,0x41150002,0x20060010,0x200a0600,
     0x600000f0,0x20160a00,0x20150001,0x31161500,0x31160708,0x20151600,0x30161500,
     0x41160002,0x30161508,0x20071600]

def raw (f : File) (k : Kind) := (pcs k).map (fetch (text f))

def check (x : Loaded) (k : Kind) :=
  CodeCarry.check x (capture k) (beginAt k) 4 (CodeCarry.loaded 4) (cold k) &&
  (k != .margin || decide (collateral x.file)) &&
  raw x.file k == words k &&
  CodeSteps.walk (text x.file) (CodeOrigin.start (card k)) (beginAt k) []
    ((pcs k).tail ++ [CodeOrigin.start (card k)])

def scan (x : Loaded) :=
  [Kind.margin,.perps].all fun k => x.file.owner != (card k).owner || check x k

structure Verified (x : Loaded) (k : Kind) : Prop where
  carry : CodeCarry.Verified x (capture k) (beginAt k) 4 (CodeCarry.loaded 4)
  literal : k = .margin → collateral x.file
  code : raw x.file k = words k
  walk : CodeSteps.Visit (text x.file) (beginAt k) (CodeOrigin.start (card k))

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
  refine ⟨CodeCarry.verified copied,?_,code,CodeSteps.visited walk .initial⟩
  intro eq
  simpa [eq] using key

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

/-- This fragment only uses nonnegative offsets, one encoded word, and BNE to zero.
    The tests collect the words that must be nonzero, most recent first. -/
def step (h : Host) (s : State) (w : Nat) : State :=
  let r := s.reg
  let op := w >>> 24
  let d := (w >>> 16) % 256
  let a := (w >>> 8) % 256
  let b := w % 256
  if op = 0x20 then s.set d (r a + b)
  else if op = 0x30 then s.set d (s.mem (r a + b))
  else if op = 0x31 then {s with mem := write s.mem (r d + b) (r a)}
  else if op = 0x34 then s.set d (h.literal (w % 65536))
  else if op = 0x0e then s.set d (if r a = r b then 1 else 0)
  else if op = 0x0f then s.set d (if r a = r b then 0 else 1)
  else if op = 0x41 then {s with tests := r d :: s.tests}
  else if w = 0x62010035 then s.set 10 (h.encode (r 10) (s.mem (r 11)) (r 12))
  else if w = 0x60000056 then s.set 10 (h.path (r 10) (r 11))
  else if w = 0x60000050 then s.set 10 (h.read (r 10))
  else if w = 0x62010036 then s.set 10 (h.unpack (r 10) (r 11))
  else if w = 0x600000f0 then s.set 10 (h.allocate (r 10))
  else if w = 0x600000e0 then s.set 10 (h.publish (r 10))
  else if w = 0x62010140 then
    let out := h.convert (r 10) (r 11) (r 12) (r 13) (r 14)
    (s.set 10 out.1).set 11 out.2
  else {s with valid := false}

def record (h : Host) (key : Nat) :=
  h.read (h.path (h.literal 33) (h.encode (h.literal 0) key 1))

def market (h : Host) (m : Memory) (frame key : Nat) :=
  write m (frame + 72) key (h.unpack (h.literal 34) (record h key) + 8)

def quantity (h : Host) (amount : Nat) := h.convert (h.publish amount) 0 0 0 1

def execute (f : File) (k : Kind) (h : Host) (r : Nat → Nat) (m : Memory) :=
  (raw f k).foldl (step h) (initial r m)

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
  rw [ok.code]
  let a := write m (r 31 + 72) (r 24)
  let key := a (r 31 + 72)
  let value := a (h.unpack (h.literal 34) (record h key) + 8)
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
  rw [ok.code]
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
    (slots : ∀ p ∈ CodeCarry.loaded 4, r p.1 = a.load (a.reg 10) (8*p.2)) :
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
theorem published (ok : Verified x k) (site : CodeOrigins.Bound x (card k))
    {root : CodeImage.Root} {stack prior : List Nat} (mem : root ∈ x.directory)
    (path : CodePassage.History (text x.file) (root.address / 4) ⟨beginAt k,stack⟩ prior) :
    ∃ before saved tail, CodePassage.History (text x.file) (root.address / 4)
      ⟨capture k,saved⟩ before ∧
    prior = tail ++ (CodePassage.previous (capture k + 5) 5 ++ before) ∧
    ∀ a : Algebra Nat, ∃ loaded,
      CodeSelection.run x.file a (CodeSelection.initial a) (CodeCarry.front (capture k) 4) =
        some loaded ∧
      ∀ (change : CodeCarry.Changes Nat) (h : Host) (m : Memory) (pub : CodePublish.Primitives Nat),
        let r := CodeCarry.replay (text x.file) change loaded tail
        let s := execute x.file k h r m
        (success s ↔ ready h r k) ∧
        (success s → ∃ out,
          CodeDelivery.release x.file (card k) (selection a s) pub = some out ∧
          out.log = arguments a h m (r 31) k) := by
  obtain ⟨before,saved,tail,history,split,_,copy⟩ := ok.carry.trace root mem stack prior path
  refine ⟨before,saved,tail,history,split,?_⟩
  intro a
  obtain ⟨loaded,ran,_,kept⟩ := copy Nat a
  refine ⟨loaded,ran,?_⟩
  intro change h m pub r s
  have result := selected ok h r m a (kept change)
  refine ⟨result.1,fun _ => ?_⟩
  obtain ⟨out,released,log,_⟩ := CodeDelivery.exact site.delivery (selection a s) pub
  exact ⟨out,released,log.trans result.2⟩

end SoraSwap.CodeComputed
