/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Computed
import SoraSwap.CodeMoveError

/-!
Complement the two computed transfer paths. Check the taken branch, the
zero tag stored and reloaded from the error box, the constant guard and
the jump to the shared abort stub. The host model and frame arithmetic
are the same as on the successful paths. A host trap before the abort
or the runtime's handling of the abort is outside this replay.
-/
namespace SoraSwap.CodeC10ComputeFailure
open CodeC10Computed (Kind card Host State Memory initial record quantity ready)
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Word (Inst)
open CodeC10Literals (metadata Within kind size start data body scalar)
open CodeC10Header (part)
open NoritoChecksum (little crc)
open CodeRouteRecord (sized identifier vector sameBytes)

def slot : Kind → Nat | .margin => 17 | .perps => 25
def reason : Kind → Nat | .margin => 15 | .perps => 1627965731
def helper : Kind → CodeMoveSpec.Kind | .margin => .margin | .perps => .perps

theorem names (k : Kind) :
    (helper k).error = reason k ∧
    CodeMoveError.identity (helper k) =
      (if k = .margin then "PortfolioMargin::MarginError" else "PerpsEngine::PerpsEngineError") ∧
    CodeMoveError.label (helper k) =
      (if k = .margin then "IncompleteMarketConfiguration" else "InvalidAmount") := by
  cases k <;> decide +kernel

-- Enumerate the complete reference bodies in numeric code order, since
-- the digest is fixed to these specific bytes. The C10 image reader
-- independently recomputes all pointer digests before generating Lean.
def variants : Kind → List (Nat × String)
  | .margin =>
    [(1,"MarketMissing"), (2,"MarketAlreadyExists"),
     (3,"InvalidRiskWeight"), (4,"InvalidLiquidationThreshold"),
     (5,"AccountMissing"), (6,"AccountOwnerMismatch"),
     (7,"AccountMarketMismatch"), (8,"MarketOwnerMismatch"),
     (9,"InvalidCollateral"), (10,"InsufficientCollateral"),
     (11,"InvalidExposure"), (12,"InsufficientExposure"),
     (13,"MarginUnhealthy"), (14,"AccountHealthy"),
     (15,"IncompleteMarketConfiguration"), (16,"ExposureNotApproved"),
     (17,"ApprovalBelowLockedExposure"), (18,"InvalidLiquidationPenalty"),
     (19,"SelfTransfer")]
  | .perps =>
    [(4220345,"LeverageExceedsMarketCap"), (52528652,"UseClosePosition"),
     (127690675,"OracleSlotReplay"), (178003288,"InvalidAuthoritySeparation"),
     (247918534,"InvalidResultingMargin"), (282689467,"EngineNotInitialized"),
     (310264421,"InvalidMarkPrice"), (312379237,"InvalidUtilisationClamp"),
     (453095927,"PositionNotManageable"), (479437239,"NoFundingOwed"),
     (676701842,"OpenInterestCap"), (709666791,"InvalidLiquidationFee"),
     (731695455,"InvalidIndexPrice"), (758396948,"InvalidCadence"),
     (850041996,"InvalidSize"), (913417955,"InvalidBacklog"),
     (1025817365,"InvalidGuardFlags"), (1148015049,"InvalidEnabled"),
     (1229599866,"InvalidConfidence"), (1546989046,"OracleAccountMismatch"),
     (1627965731,"InvalidAmount"), (1671522821,"InvalidLeverage"),
     (1708865256,"OracleDegraded"), (1878439106,"EngineOwnerMismatch"),
     (1997052084,"InvalidOpenInterestCap"), (2069850615,"FundingOwedUnfunded"),
     (2082914943,"WithdrawalOnly"), (2089521963,"InvalidFundingCadence"),
     (2101613080,"LiquidationStress"), (2164435547,"InvalidBacklogCap"),
     (2218057235,"InvalidSafeMode"), (2235432138,"MarketBacklog"),
     (2249224927,"AutomationExecutorMismatch"), (2337340976,"MissingAttestation"),
     (2478644168,"PositionNotOpen"), (2480220062,"InvalidFundingJobId"),
     (2560373413,"MarketPaused"), (2598440921,"InvalidMaintenanceMargin"),
     (2634697019,"InsufficientMargin"), (2667576312,"InvalidLiquidationStressLimit"),
     (2693425913,"InvalidMaxItems"), (2701499375,"InvalidLiquidationJobId"),
     (2715695366,"PositionOwnerMismatch"), (2808899432,"InvalidBacklogLimit"),
     (2830783532,"InvalidEntryPrice"), (2911289187,"InvalidMargin"),
     (3043703974,"MarketMissing"), (3102299734,"InvalidOracleStaleSlots"),
     (3108157794,"PositionNotClosed"), (3157909582,"EngineBacklog"),
     (3170517613,"MarketGuarded"), (3198987422,"PositionQueued"),
     (3250361834,"ScanSizeExceedsCap"), (3301866863,"InvalidChangeDelay"),
     (3302846095,"MaxItemsTooHigh"), (3511199014,"InvalidLeverageCap"),
     (3552132918,"InvalidFundingRate"), (3565780252,"InvalidOracleSlot"),
     (3644206669,"InvalidScanSize"), (3655001485,"AutomationSafeMode"),
     (3697031875,"ConfidenceTooWide"), (3701990448,"MarketUtilisationClamp"),
     (3761902256,"OracleStale"), (3859931018,"MaintenanceMargin"),
     (3870223813,"InitialMargin"), (3917543018,"PositionMissing"),
     (4090115736,"InvalidMarketActiveFlag"), (4104314977,"CollateralPoolSettle"),
     (4154998114,"InsufficientInitialMargin")]

def errorTable (k : Kind) :=
  sized (identifier (CodeMoveError.identity (helper k))) ++
    sized (vector ((variants k).map fun (n,s) => sized (identifier s) ++ sized (little 4 n)))

def digest : Kind → Nat
  | .margin => 0x430b4d29264c70b6bc152ef864aae3640464c75c9294e1a2925374937c8d9d15
  | .perps => 0x07f74c715dfaf7844f1e5af494e1bf98598dc634a7802cc0688b98bcd917337b

/-- Read the C10 fields directly. Reuse the enum row parser to require
    a unique matching CNTR table and a unique variant with the given
    code and name in that same table. -/
def declared (f : File) (k : Kind) : Bool := Id.run do
  let i := slot k
  let n := size f i - 40
  let value : CodeC10Header.Header := ⟨n,part f.raw (body f i) n⟩
  let some h := metadata f 11 | return false
  let some (count,rows) := CodeMoveError.vector h | return false
  return sameBytes value (errorTable k) && CodeMoveError.findRow (helper k) value count rows false &&
    CodeMoveError.inspect (helper k) value

def errorLiteral (f : File) (k : Kind) :=
  let i := slot k
  let len := if k = .margin then 597 else 1852
  Within f i ∧ kind f i = 0 ∧ size f i = len ∧
    part f.raw (start f i) 7 = (if k = .margin then 0x55020000010900 else 0x3c070000010900) ∧
    part f.raw (data f i) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f i + 23) 8 = len - 40 ∧ part f.raw (data f i + 39) 1 = 2 ∧
    declared f k = true ∧
    part f.raw (data f i + 31) 8 = (crc (errorTable k)).toNat ∧
    part f.raw (data f i + len) 32 = digest k

instance (f : File) (k : Kind) : Decidable (errorLiteral f k) := by
  unfold errorLiteral; dsimp only; infer_instance

def pcs : Kind → List Nat
  | .margin =>
    List.range' 1993 13 ++ List.range' 2071 8 ++ [2018,2019] ++
    List.range' 2079 6 ++ List.range' 368 6
  | .perps =>
    List.range' 8767 12 ++ List.range' 8827 9 ++ [8787,8788] ++
    List.range' 8836 6 ++ List.range' 1048 6

def guardBlock (k : Kind) := (CodeC10Computed.operations k).take (if k = .margin then 13 else 12)

def boxBlock : Kind → List Inst
  | .margin =>
    [.immediate 0x20 24 0 16, .immediate 0x20 10 24 0, .syscall 0xf0,
     .immediate 0x20 22 10 0, .immediate 0x20 21 0 0, .store 21 22 0,
     .immediate 0x20 20 22 0, .jal 0 (-60),
     .immediate 0x30 22 20 0, .branch 0x40 22 0 60]
  | .perps =>
    [.immediate 0x20 6 0 16, .immediate 0x20 10 6 0, .syscall 0xf0,
     .immediate 0x20 22 10 0, .immediate 0x20 20 0 0, .store 20 22 0,
     .store 8 22 8, .immediate 0x20 21 22 0, .jal 0 (-48),
     .immediate 0x30 22 21 0, .branch 0x40 22 0 48]

def handler : Kind → List Inst
  | .margin =>
    [.immediate 0x20 24 0 15, .immediate 0x20 9 0 1, .branch 0x40 9 0 4,
     .immediate 0x20 11 24 0, .literal 0x34 10 17, .jal 0 (-1716)]
  | .perps =>
    [.literal 0x35 8 24, .immediate 0x20 5 0 1, .branch 0x40 5 0 4,
     .immediate 0x20 11 8 0, .literal 0x34 10 25, .jal 0 (-7793)]

def stub : List Inst :=
  [.syscall 0xe0, .immediate 0x20 12 0 0, .immediate 0x20 13 0 0,
   .immediate 0x20 14 0 0, .immediate 0x20 15 0 0, .syscall 4]

def instructions (k : Kind) := guardBlock k ++ boxBlock k ++ (handler k ++ stub)
def words (k : Kind) := (instructions k).map CodeC10Word.encode
def raw (f : File) (k : Kind) := (pcs k).map (CodeFlow.fetch (text f))

/-- Require every adjacent PC to match the control projection. Only
    BEQ against zero consumes an outcome. Abort must be the last step. -/
def route : List (Nat × Inst) → List Bool → Bool
  | [], _ => false
  | [(_, .syscall 4)], [] => true
  | [_], _ => false
  | (pc,i) :: (dst,j) :: rest, tests =>
    let more := (dst,j) :: rest
    match CodeC10Control.project pc i with
    | .next => dst == pc+1 && route more tests
    | .host n => n != 4 && dst == pc+1 && route more tests
    | .jump target => dst == target && route more tests
    | .branch target =>
      match i, tests with
      | .branch 0x40 _ 0 _, taken :: tail =>
        dst == (if taken then target else pc+1) && route more tail
      | _, _ => false
    | _ => false

def services (code : List Inst) := code.filterMap fun i => match i with
  | .syscall n => some n
  | _ => none

def calls : Kind → List Nat
  | .margin => [0x10035,0x56,0x50,0xf0,0xe0,4]
  | .perps => [0xe0,0x10140,0xf0,0xe0,4]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem layout (k : Kind) :
    (words k).mapM CodeC10Word.decode = some (instructions k) ∧
    (pcs k).length = (instructions k).length ∧
    (pcs k).head? = some (CodeC10Computed.beginAt k) ∧
    route ((pcs k).zip (instructions k)) [true,true,false] = true ∧
    services (instructions k) = calls k ∧ 0xa9 ∉ calls k := by
  cases k <;> decide +kernel

theorem noWrite (k : Kind) (op : AssetAccess.Op) : CodePolicy.number op ∉ calls k := by
  cases k <;> cases op <;> decide +kernel

def stop : Kind → Nat | .margin => 373 | .perps => 1053

def check (x : Loaded) (k : Kind) :=
  raw x.file k == words k && (k != .perps || scalar x.file 24 == some (reason k)) &&
    decide (errorLiteral x.file k) &&
    CodeC10Steps.walk (text x.file) (stop k) (CodeC10Computed.beginAt k) [] (pcs k).tail

def scan (x : Loaded) :=
  [Kind.margin,.perps].all fun k => x.file.owner != (card k).owner || check x k

structure Verified (x : Loaded) (k : Kind) : Prop where
  computed : CodeC10Computed.Verified x k
  code : raw x.file k = words k
  value : k = .perps → scalar x.file 24 = some (reason k)
  literal : errorLiteral x.file k
  walk : CodeC10Steps.Visit (text x.file) (CodeC10Computed.beginAt k) (stop k)

def All (files : List Loaded) :=
  ∀ x ∈ files, ∀ k, x.file.owner = (card k).owner → Verified x k

variable {x : Loaded} {k : Kind} {files : List Loaded}

theorem verified (prior : CodeC10Computed.All files) (checked : files.all scan = true) : All files := by
  intro x mem k owner
  have found : k ∈ [Kind.margin,.perps] := by cases k <;> simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked x mem) k found
  have h : check x k = true := by simpa [owner] using h
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨code,value⟩,literal⟩,walk⟩ := h
  exact ⟨prior x mem k owner,code,fun eq => by simpa [eq] using value,
    literal,CodeC10Steps.visited walk .initial⟩

structure Trace where
  cpu : State
  posts : List Nat
  abort : Option (List Nat)

def args (s : State) := [s.reg 10,s.reg 11,s.reg 12,s.reg 13,s.reg 14,s.reg 15]

/-- Log only explicit INPUT_PUBLISH_TLV inputs. The static route checks
    the destination of each jump and requires the abort to be terminal. -/
def step (f : File) (h : Host) (s : Trace) (i : Inst) : Trace :=
  match i with
  | .jal 0 _ => s
  | .literal 0x35 d n =>
    match scalar f n with
    | some v => {s with cpu := s.cpu.set d v}
    | none => {s with cpu := {s.cpu with valid := false}}
  | .syscall 4 => {s with abort := some (args s.cpu)}
  | .syscall 0xe0 =>
    {s with cpu := CodeC10Computed.step h s.cpu i, posts := s.posts ++ [s.cpu.reg 10]}
  | _ => {s with cpu := CodeC10Computed.step h s.cpu i}

def run (f : File) (k : Kind) (h : Host) (r : Nat → Nat) (m : Memory) :=
  match (raw f k).mapM CodeC10Word.decode with
  | some code => code.foldl (step f h) ⟨initial r m,[],none⟩
  | none => ⟨{initial r m with valid := false},[],none⟩

def decisions (s : Trace) := s.cpu.tests.reverse.map (· == 0)
def accepted (s : Trace) := s.cpu.valid = true ∧ decisions s = [true,true,false]
def firstTest (h : Host) (r : Nat → Nat) : Kind → Nat
  | .margin => if record h (r 24) = 0 then 0 else 1
  | .perps => if (quantity h (r 8)).2 = 0 then 1 else 0

def input (r : Nat → Nat) : Kind → List Nat
  | .margin => []
  | .perps => [r 8]

def packet (h : Host) (k : Kind) := [h.publish (h.literal (slot k)),reason k,0,0,0,0]

def Before (s : Trace) (log tests : List Nat) :=
  s.cpu.valid = true ∧ s.cpu.reg 0 = 0 ∧ s.cpu.tests = tests ∧ s.posts = log ∧ s.abort = none

variable (f : File) (h : Host) (r : Nat → Nat) (m : Memory)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem tested (k : Kind) :
    Before ((guardBlock k).foldl (step f h) ⟨initial r m,[],none⟩)
      (input r k) [firstTest h r k] := by
  cases k with
  | margin =>
    refine ⟨rfl,rfl,?_,rfl,rfl⟩
    change [if record h (CodeC10Computed.write m (r 31+72) (r 24) (r 31+72)) = 0
      then 0 else 1] = [if record h (r 24) = 0 then 0 else 1]
    simp [CodeC10Computed.write]
  | perps => exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem boxed (k : Kind) {s : Trace} {log tests : List Nat}
    (pre : Before s log tests) :
    Before ((boxBlock k).foldl (step f h) s) log (0 :: tests) := by
  obtain ⟨valid,zero,guards,posts,abort⟩ := pre
  let base := h.allocate (s.cpu.reg 0 + 16)
  cases k <;> refine ⟨valid,zero,?_,posts,abort⟩
  · change CodeC10Computed.write s.cpu.mem base (s.cpu.reg 0) base :: s.cpu.tests = _
    simp [CodeC10Computed.write,zero,guards]
  · change CodeC10Computed.write (CodeC10Computed.write s.cpu.mem base (s.cpu.reg 0))
      (base+8) (s.cpu.reg 8) base :: s.cpu.tests = _
    simp [CodeC10Computed.write,zero,guards]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem handled {s : Trace} {log tests : List Nat} (pre : Before s log tests)
    (value : k = .perps → scalar f 24 = some (reason k)) :
    let out := (handler k ++ stub).foldl (step f h) s
    out.cpu.valid = true ∧ out.cpu.tests = 1 :: tests ∧
    out.posts = log ++ [h.literal (slot k)] ∧ out.abort = some (packet h k) := by
  obtain ⟨valid,zero,guards,posts,_⟩ := pre
  cases k with
  | margin =>
    refine ⟨valid,?_,?_,?_⟩
    · change (s.cpu.reg 0 + 1) :: s.cpu.tests = _
      rw [zero,guards]
    · exact congrArg (· ++ [h.literal 17]) posts
    · change some [h.publish (h.literal 17),s.cpu.reg 0 + 15,s.cpu.reg 0,s.cpu.reg 0,
                   s.cpu.reg 0,s.cpu.reg 0] = _
      rw [zero]; rfl
  | perps =>
    have loaded : step f h s (.literal 0x35 8 24) =
        {s with cpu := s.cpu.set 8 (reason .perps)} := by
      simp [step,value rfl]
    simp only [handler,List.cons_append,List.foldl_cons,loaded]
    refine ⟨valid,?_,?_,?_⟩
    · change (s.cpu.reg 0 + 1) :: s.cpu.tests = _
      rw [zero,guards]
    · exact congrArg (· ++ [h.literal 25]) posts
    · change some [h.publish (h.literal 25),reason .perps,s.cpu.reg 0,s.cpu.reg 0,
                   s.cpu.reg 0,s.cpu.reg 0] = _
      rw [zero]; rfl

/-- Compute the branch operands and the observations of the candidate
    abort path. Only an accepted trace satisfies the checked PC sequence. -/
theorem replay (ok : Verified x k) :
    let out := run x.file k h r m
    out.cpu.valid = true ∧ out.cpu.tests = [1,0,firstTest h r k] ∧
    out.posts = input r k ++ [h.literal (slot k)] ∧ out.abort = some (packet h k) := by
  unfold run
  rw [ok.code,(layout k).1]
  simp only [instructions,List.foldl_append]
  have step1 := tested x.file h r m k
  have step2 := boxed x.file h k step1
  simpa only [List.foldl_append] using handled x.file h step2 ok.value

attribute [local irreducible] run

/-- The failed lookup or conversion and the successful computation are
    complementary. The error route observes no asset or dispatch service. -/
theorem rejected (ok : Verified x k) :
    let out := run x.file k h r m
    (accepted out ↔ ¬ ready h r k) ∧
    (accepted out ↔ ¬ CodeC10Computed.success (CodeC10Computed.execute x.file k h r m)) ∧
    (accepted out →
      route ((pcs k).zip (instructions k)) (decisions out) = true ∧
      services (instructions k) = calls k ∧ 0xa9 ∉ calls k ∧
      (∀ op, CodePolicy.number op ∉ calls k) ∧
      out.posts = input r k ++ [h.literal (slot k)] ∧ out.abort = some (packet h k)) := by
  obtain ⟨valid,tests,posts,abort⟩ := replay h r m ok
  have cond : accepted (run x.file k h r m) ↔ ¬ ready h r k := by
    unfold accepted decisions
    rw [valid,tests]
    cases k <;> simp [firstTest,ready]
  have guard : CodeC10Computed.success (CodeC10Computed.execute x.file k h r m) ↔
      ready h r k := by
    cases k with
    | margin => exact (CodeC10Computed.margin h r m ok.computed).1
    | perps => exact (CodeC10Computed.perps h r m ok.computed).1
  obtain ⟨_,_,_,path,callsEq,noDispatch⟩ := layout k
  refine ⟨cond,cond.trans (not_congr guard.symm),fun agrees =>
    ⟨?_,callsEq,noDispatch,noWrite k,posts,abort⟩⟩
  rw [agrees.2]
  exact path

/-- With the same host, the accepted traces have identical explicit
    publications and abort arguments regardless of the initial memory
    and registers, except for the amount published before conversion. -/
theorem sameObservations (ok : Verified x k)
    (other : Nat → Nat) (mem : Memory) (amount : k = .perps → r 8 = other 8)
    (left : accepted (run x.file k h r m)) (right : accepted (run x.file k h other mem)) :
    let a := run x.file k h r m
    let b := run x.file k h other mem
    a.posts = b.posts ∧ a.abort = b.abort := by
  obtain ⟨_,_,_,_,p₁,a₁⟩ := (rejected h r m ok).2.2 left
  obtain ⟨_,_,_,_,p₂,a₂⟩ := (rejected h other mem ok).2.2 right
  have inputs : input r k = input other k := by
    cases k with
    | margin => rfl
    | perps => simp [input,amount rfl]
  exact ⟨p₁.trans ((congrArg (· ++ [h.literal (slot k)]) inputs).trans p₂.symm),
    a₁.trans a₂.symm⟩

end SoraSwap.CodeC10ComputeFailure
