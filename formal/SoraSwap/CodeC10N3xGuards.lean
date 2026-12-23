/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xBatch

/-!
N3x guards in the three public asset methods. Replay comparison windows
with the same C10 arithmetic interpreter as the private quotes. Entry
words come from the activation checker, including on zero legs. Assume
faithful state and private returns and successful numeric services with
the exact units of CodeQuoteEval. Control flow between windows is separate.
-/
namespace SoraSwap.CodeC10N3xGuards
open CodeC10N3xBatch (Site card present expected Ready)
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Word (decode Inst)
open CodeFlow (fetch)
open CodeC10Recipes (jobs goals entry)
open CodeRecipes (Job profile)
open CodeFacts (Word Loc Bank Extends)
open CodeC10Values (Run step)
open CodeC10N3xAmounts (straight replay traced prefixHistory)
open CodeQuoteIR (Expr Shape State)
open CodeQuoteEval (Inputs eval)
open N3xExecution.Projection

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

inductive Method where
  | burn | claim | deposit
  deriving DecidableEq

def method : Site → Method
  | .outA | .outB | .outC | .burn => .burn
  | .feeA | .feeB | .feeC => .claim
  | .inA | .inB | .inC | .mint => .deposit

def job : Method → Job
  | .burn => jobs[3]
  | .claim => jobs[4]
  | .deposit => jobs[5]

def sites : List Site := [.outA,.outB,.outC,.feeA,.feeB,.feeC,.inA,.inB,.inC]

def start : Site → Nat
  | .outA => 311 | .outB => 349 | .outC => 387
  | .feeA => 709 | .feeB => 747 | .feeC => 785
  | .inA => 930 | .inB => 968 | .inC => 1006
  | _ => 0

def pc (i : Site) := start i + 3

def src : Site → Nat
  | .outA | .feeB | .inC => 9
  | .outB | .feeC => 8
  | .outC => 7
  | .feeA | .inB => 23
  | .inA => 24
  | _ => 0

def word : Site → Word
  | .outA => CodeRecipes.one 2651 6 0
  | .outB => CodeRecipes.one 2651 6 1
  | .outC => CodeRecipes.one 2651 6 2
  | .feeA => .value 3 (.lit 25)
  | .feeB => .value 3 (.lit 26)
  | .feeC => .value 3 (.lit 27)
  | .inA => .param 0 | .inB => .param 1 | .inC => .param 2
  | _ => .num 0

variable {n : Nat}

def active (input : Input n) (i : Site) : Prop :=
  match input,i with
  | .burn _,.outA | .burn _,.outB | .burn _,.outC
  | .claimFees _,.feeA | .claimFees _,.feeB | .claimFees _,.feeC
  | .deposit ..,.inA | .deposit ..,.inB | .deposit ..,.inC => True
  | _,_ => False

def amount (c : Config n) (book : Book) (input : Input n) (i : Site) : Nat :=
  match input,i with
  | .burn q,.outA => (amounts c book q).1
  | .burn q,.outB => (amounts c book q).2.1
  | .burn q,.outC => (amounts c book q).2.2
  | .claimFees _,.feeA => book.basket.a.fees
  | .claimFees _,.feeB => book.basket.b.fees
  | .claimFees _,.feeC => book.basket.c.fees
  | .deposit a _ _,.inA => a
  | .deposit _ b _,.inB => b
  | .deposit _ _ d,.inC => d
  | _,_ => 0

def trading (input : Input n) : Prop :=
  match input with
  | .tolerance _ => False
  | _ => True

def root : Input n → Method
  | .deposit .. => .deposit
  | .claimFees _ => .claim
  | _ => .burn

def testPC : Method → Nat
  | .burn => 287 | .claim => 678 | .deposit => 926

def assertPC (input : Input n) := testPC (root input)

def total (c : Config n) (book : Book) : Input n → Nat
  | .burn q => sum (amounts c book q)
  | .claimFees _ => reserves book
  | .deposit a b d => minted c a b d
  | .tolerance _ => 0

/-- Private return words use the same ticket and slot as publication. -/
def quantity (c : Config n) (book : Book) (input : Input n) (d : CodeResolved.Dependency) :
    Option Nat :=
  match input,d with
  | .burn _,.redeemed k _ => (CodeC10N3xBatch.result c book input)[k]?
  | .deposit ..,.minted .. => (CodeC10N3xBatch.result c book input)[0]?
  | .claimFees _,.scalar "FeeReserveUsdt" .quantity => some book.basket.a.fees
  | .claimFees _,.scalar "FeeReserveUsdc" .quantity => some book.basket.b.fees
  | .claimFees _,.scalar "FeeReserveKusd" .quantity => some book.basket.c.fees
  | .deposit a _ _,.param ⟨"usdt_in",.quantity⟩ => some a
  | .deposit _ b _,.param ⟨"usdc_in",.quantity⟩ => some b
  | .deposit _ _ d,.param ⟨"kusd_in",.quantity⟩ => some d
  | _,_ => none

def arguments (c : Config n) (book : Book) (input : Input n) (j : Job)
    (state : Bank) (locations : List Loc) : Option (List Nat) := do
  let ws ← locations.mapM state
  ws.mapM fun w => (CodeC10Resolved.decode j w).bind (quantity c book input)

def seed (j : Job) (locations : List Loc) : State :=
  locations.zipIdx.foldl (fun s pair =>
    let w := CodeQuoteIR.Word.value (.arg pair.2)
    match pair.1 with
    | .reg r => s.set r w
    | .stack off => {s with stack := (CodeQuoteIR.top-j.bytes+off,w)::s.stack}
    | _ => s)
    ⟨[(31,.frame (CodeQuoteIR.top-j.bytes))],[],[]⟩

abbrev Fork := Expr × Nat × Nat

/-- Require sequential execution up to a real decoded conditional fork.
The addresses are selected on nonzero and zero respectively. -/
def window (f : File) (shape : Shape) : Nat → Nat → State → Option Fork
  | 0,k,s => do
    let .fork e yes no _ ← CodeC10N3xCompute.step f shape k s | none
    return (e,yes,no)
  | fuel+1,k,s => do
    let .next dest t ← CodeC10N3xCompute.step f shape k s | none
    guard (dest = k+1)
    window f shape fuel (k+1) t

def extract (f : File) (j : Job) (first last : Nat) (locations : List Loc) :=
  window f ⟨j.root,j.bytes,j.params.length,0⟩ (last-first) first (seed j locations)

def direction (env : Inputs) (last : Nat) (args : List Nat) (fork : Fork) :=
  let dest := if eval env args env.scratch fork.1 ≠ 0 then fork.2.1 else fork.2.2
  decide (dest ≠ last + 1)

def evaluate (f : File) (c : Config n) (book : Book) (input : Input n)
    (env : Inputs) (j : Job) (first last : Nat) (locations : List Loc)
    (s : Bank) : Option Bool := do
  let args ← arguments c book input j s locations
  let fork ← extract f j first last locations
  return direction env last args fork

def leg (i : Site) : List Loc := [.reg (src i)]

def gateStart : Method → Nat
  | .burn => 271 | .claim => 663 | .deposit => 920

def gateArgs : Method → List Loc
  | .burn => [.reg 9,.reg 8,.reg 7]
  | .claim => [.reg 23,.reg 9,.reg 8]
  | .deposit => [.stack 24]

def gateWords : Method → List Word
  | .burn => [word .outA,word .outB,word .outC]
  | .claim => [word .feeA,word .feeB,word .feeC]
  | .deposit => [CodeC10Recipes.minted]

def gateExpr : Method → Expr
  | .deposit => .arg 0
  | _ => .add (.add (.arg 0) (.arg 1)) (.arg 2)

def read (f : File) (k : Nat) := decode (fetch (text f) k)

def instructions (f : File) (k r : Nat) :=
  read f k = some (.immediate 0x20 10 r 0) ∧
  read f (k+1) = some (.literal 0x34 11 15) ∧
  read f (k+2) = some (.syscall 0x1014e) ∧
  read f (k+3) = some (.branch 0x40 10 0 35)

instance (f : File) (k r : Nat) : Decidable (instructions f k r) := by
  unfold instructions; infer_instance

def branchCheck (f : File) (i : Site) :=
  decide (instructions f (start i) (src i) ∧
    extract f (job (method i)) (start i) (pc i) (leg i) =
      some (.lt (.num 0) (.arg 0),pc i + 1,pc i + 35))

def distance (m : Method) := gateStart m - entry (job m)

def gateCheck (f : File) (m : Method) :=
  let j := job m
  let s := replay f (entry j) CodeC10Values.initial (distance m)
  straight f (entry j) (distance m + 1) &&
    decide ((gateArgs m).mapM s = some (gateWords m) ∧ s (.reg 31) = some (.frame 0) ∧
      extract f j (gateStart m) (testPC m) (gateArgs m) =
        some (.lt (.num 0) (gateExpr m),testPC m + 4,testPC m + 1))

def route (m : Method) (goal : Nat) :=
  (List.range' (entry (job m)+1) (goal - entry (job m))).filter fun k =>
    k ≤ testPC m || testPC m + 4 ≤ k

def reachable (f : File) (m : Method) (goal : Nat) :=
  CodeC10Walk.walk f [] goal (entry (job m)) CodeC10Values.initial (route m goal)

def walks (f : File) :=
  sites.all (fun i => reachable f (method i) (start i)) &&
   [Method.burn,.claim,.deposit].all (fun m => reachable f m (gateStart m))

def check (f : File) :=
  walks f && decide (CodeC10Literals.numeric f 15 ⟨.quantity,0,0⟩) &&
    sites.all (branchCheck f) && [Method.burn,.claim,.deposit].all (gateCheck f)


variable {x : Loaded} {f : File} {i : Site} {m : Method} {s : Bank}
  {c : Config n} {book : Book} {input : Input n} {choose : Nat → Bool}

def sameMethod (i : Site) :=
  jobs.all fun j => j.owner != (card i).owner || j.method != (card i).method ||
    decide (j = job (method i))

theorem identified (i : Site) :
    sameMethod i = true ∧ profile (job (method i)) present = [] := by
  cases i <;> decide +kernel

theorem activation (ok : Ready x) (i : Site) :
    ∃ g, CodeC10Activation.Activation x (card i) (job (method i)) present g := by
  obtain ⟨j,g,a,_,name,_⟩ := ok.all i
  have h := List.all_eq_true.mp (identified i).1 _ a.checked.job
  rw [← a.checked.location.1,name] at h
  have eq : j = job (method i) := by simpa using h
  exact ⟨g,eq ▸ a⟩

def places (i : Site) :=
  (goals (job (method i)) []).all fun g => g.start != pc i + 1 ||
    g.terms.any fun t => decide (t.2 = (CodeCatalog.Place.reg (src i),word i))

theorem layout (mem : i ∈ sites) :
    CodeC10Origin.start (card i) = pc i + 1 ∧
    (card i).pc + 1 = pc i + 35 ∧
    0 < src i ∧ (src i < 10 ∨ 15 < src i) ∧
    places i = true ∧ CodeC10Resolved.decode (job (method i)) (word i) = (expected i)[3]? := by
  cases i <;> first | exact False.elim ((by decide : ¬ _ ∈ sites) mem) | decide +kernel

theorem atSelection (ok : Ready x) (mem : i ∈ sites)
    (path : Run x.file [] (entry (job (method i))) (pc i+1) s) :
    s (.reg (src i)) = some (word i) := by
  obtain ⟨g,a⟩ := activation ok i
  obtain ⟨address,_,_,_,known,_⟩ := layout mem
  have goal := a.checked.goal
  rw [(identified i).2] at goal
  have row := List.all_eq_true.mp known _ goal
  have loc := a.checked.location.2.1.symm.trans address
  rw [loc,bne_self_eq_false,Bool.false_or] at row
  obtain ⟨term,hit,eq⟩ := List.any_eq_true.mp row
  have actual := (a.checked.reached (s := s)
    (by rw [address,(identified i).2]; exact path)).2 term hit
  have same := of_decide_eq_true eq
  rw [show term.2.1 = _ from congrArg Prod.fst same,
      show term.2.2 = _ from congrArg Prod.snd same] at actual
  exact actual

theorem zero (verified : check f = true) :
    CodeC10Literals.numeric f 15 ⟨.quantity,0,0⟩ := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at verified
  exact verified.1.1.2

theorem branch (verified : check f = true) (mem : i ∈ sites) :
    instructions f (start i) (src i) ∧
    extract f (job (method i)) (start i) (pc i) (leg i) =
      some (.lt (.num 0) (.arg 0),pc i+1,pc i+35) := by
  simp only [check,Bool.and_eq_true] at verified
  exact of_decide_eq_true (List.all_eq_true.mp verified.1.2 _ mem)

variable {k r first : Nat}

/-- The value analysis leaves the GT host result unknown. Consequently
its least successor bank admits a fallthrough for *every* entry bank.
The source register survives all four instructions in that extension.
This is a symbolic path, with no assumption that the actual guard passed. -/
theorem extend (ins : instructions f k r) (saved : r < 10 ∨ 15 < r)
    (path : Run f [] first k s) :
    ∃ t, Run f [] first (k+4) t ∧ t (.reg r) = s (.reg r) := by
  unfold instructions read at ins
  obtain ⟨move,lit,host,beq⟩ := ins
  let a := step f [] k s
  let b := step f [] (k+1) a
  let d := step f [] (k+2) b
  have one : Run f [] first (k+1) a := by
    refine .more path ?_ (fun _ _ h => h)
    rw [CodeC10Values.next,CodeC10Control.instruction,CodeC10Control.control,move]
    exact List.mem_cons_self
  have two : Run f [] first (k+2) b := by
    refine .more one ?_ (fun _ _ h => h)
    rw [CodeC10Values.next,CodeC10Control.instruction,CodeC10Control.control,lit]
    exact List.mem_cons_self
  have three : Run f [] first (k+3) d := by
    refine .more two ?_ (fun _ _ h => h)
    rw [CodeC10Values.next,CodeC10Control.instruction,CodeC10Control.control,host]
    exact List.mem_cons_self
  have noneAt : d (.reg 10) = none := by
    unfold d step CodeC10Values.effect
    rw [host]
    rfl
  have unknown : (CodeC10Values.taken (fetch (text f) (k+3))).run d = none := by
    unfold CodeC10Values.taken
    rw [beq]
    change (d (.reg 10)).bind _ = none
    rw [noneAt]
    rfl
  have jump : CodeC10Control.project (k+3) (.branch 0x40 10 0 35) =
      .branch (k+3+35) := by
    simp [CodeC10Control.project,CodeC10Control.target]
    split
    · omega
    congr 1
  refine ⟨step f [] (k+3) d,.more three ?_ (fun _ _ h => h),?_⟩
  · rw [CodeC10Values.next,CodeC10Control.instruction,CodeC10Control.control,beq]
    simp only [jump,unknown]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · have ne10 : r ≠ 10 := by omega
    have ne11 : r ≠ 11 := by omega
    have back : step f [] (k+3) d (.reg r) = d (.reg r) := by
      unfold step CodeC10Values.effect
      rw [beq]
      simp only [jump]
      rfl
    have preserved : d (.reg r) = b (.reg r) := by
      unfold d step CodeC10Values.effect
      rw [host]
      simp only [CodeC10Control.project,CodeC10Values.host,ite_eq_left saved]
      rfl
    rw [back,preserved]
    simp [b,a,step,CodeC10Values.effect,lit,move,CodeC10Control.project,ne10,ne11,CodeFacts.read]


/-- The comparison consumes the transfer quantity and numeric zero.
The same source word is recovered even if the real branch skips the leg. -/
theorem operands (ok : Ready x) (verified : check x.file = true) (mem : i ∈ sites)
    (path : Run x.file [] (entry (job (method i))) (start i) s) :
    let b := step x.file [] (start i+1) (step x.file [] (start i) s)
    instructions x.file (start i) (src i) ∧
    s (.reg (src i)) = some (word i) ∧
    b (.reg 10) = some (word i) ∧ b (.reg 11) = some (.lit 15) ∧
    CodeC10Literals.numeric x.file 15 ⟨.quantity,0,0⟩ ∧
    CodeC10Resolved.decode (job (method i)) (word i) = (expected i)[3]? := by
  obtain ⟨_,_,pos,saved,_,typed⟩ := layout mem
  have ins := (branch verified mem).1
  obtain ⟨_,after,same⟩ := extend ins saved path
  have source := same.symm.trans (atSelection ok mem after)
  have literal := zero verified
  refine ⟨ins,source,?_,?_,literal,typed⟩
  · obtain ⟨move,lit,_⟩ := ins
    unfold read at move lit
    simp only [step,CodeC10Values.effect,lit,CodeC10Control.project]
    change step x.file [] (start i) s (.reg 10) = _
    unfold step CodeC10Values.effect
    rw [move]
    change (CodeC10Values.compute x.file (.immediate 0x20 10 (src i) 0)).run s = _
    simp only [CodeC10Values.compute,CodeFacts.reg,
      show (src i == 0) = false by simp [Nat.ne_of_gt pos],Bool.false_eq_true,ite_false]
    change (s (.reg (src i))).bind _ = _
    rw [source]
    rfl
  · have lit := ins.2.1
    unfold read at lit
    have valid : CodeC10Literals.Within x.file 15 ∧ CodeC10Literals.kind x.file 15 = 0 :=
      ⟨literal.1.1,literal.1.2.1⟩
    simp only [step,CodeC10Values.effect,lit,CodeC10Control.project]
    change (CodeC10Values.compute x.file (.literal 0x34 11 15)).run _ = _
    rw [CodeC10Values.compute,ite_eq_left valid]
    rfl

theorem typedAmount (c : Config n) (book : Book) (hit : active input i) :
    (expected i)[3]?.bind (quantity c book input) = some (amount c book input i) := by
  cases i <;> cases input <;> first | contradiction | rfl

/-- Publication and the comparison operand use the same typed dependency,
including the private result slot, even for an omitted zero leg. -/
theorem published (ok : Ready x) (verified : check x.file = true) (mem : i ∈ sites)
    (path : Run x.file [] (entry (job (method i))) (start i) s)
    (c : Config n) (book : Book) (hit : active input i) (names : CodePublicFrame.Names n)
    (ctx : Context n) (scope : String) (fallback : CodeResolved.Dependency → String) :
    let d := (s (.reg (src i))).bind (CodeC10Resolved.decode (job (method i)))
    d = (expected i)[3]? ∧ d.bind (quantity c book input) = some (amount c book input i) ∧
    d.map (CodeC10N3xBatch.meaning names c ctx book input scope fallback) =
      some (AssetNumber.magnitude (amount c book input i)) := by
  obtain ⟨_,source,_,_,_,typed⟩ := operands ok verified mem path
  simp only [source,Option.bind_some,typed]
  refine ⟨trivial,typedAmount c book hit,?_⟩
  cases i <;> cases input <;> first | contradiction | rfl

theorem evaluated (ok : Ready x) (verified : check x.file = true) (mem : i ∈ sites)
    (path : Run x.file [] (entry (job (method i))) (start i) s)
    (c : Config n) (book : Book) (hit : active input i) (env : Inputs) :
    evaluate x.file c book input env (job (method i)) (start i) (pc i) (leg i) s =
      some (decide (amount c book input i = 0)) := by
  obtain ⟨_,source,_,_,_,typed⟩ := operands ok verified mem path
  have args : arguments c book input (job (method i)) s (leg i) =
      some [amount c book input i] := by
    simp [arguments,leg,List.mapM_cons,source,typed,typedAmount c book hit]
  have extracted := (branch verified mem).2
  simp only [evaluate,args,extracted,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    direction,eval,CodeQuoteEval.lt_test]
  by_cases pos : 0 < amount c book input i
  · simp [pos,Nat.ne_of_gt pos]
  · simp [Nat.eq_zero_of_not_pos pos]


/-- Every visit to the start of the assertion window is still on the
straight caller prefix. Strict rank descent rules out any later reentry. -/
theorem beforeGate (ok : Ready x) (verified : check x.file = true)
    (path : Run x.file [] (entry (job m)) (gateStart m) s) :
    Extends (replay x.file (entry (job m)) CodeC10Values.initial (distance m)) s := by
  have live : ∃ p, CodeC10Ranks.Valid (text x.file) (job m) p := by
    cases m
    · exact (activation ok .outA).choose_spec.checked.ranks
    · exact (activation ok .feeA).choose_spec.checked.ranks
    · exact (activation ok .inA).choose_spec.checked.ranks
  obtain ⟨p,ranks⟩ := live
  simp only [check,Bool.and_eq_true] at verified
  have passed := List.all_eq_true.mp verified.2 m (by cases m <;> decide)
  simp only [gateCheck,Bool.and_eq_true] at passed
  obtain ⟨log,history⟩ := traced path
  have fresh := (List.nodup_cons.mp (ranks.path ranks.entry history.order).2.2.2).1
  have index : entry (job m) + distance m = gateStart m := by cases m <;> rfl
  obtain ⟨visits,short⟩ := prefixHistory passed.1 history
  by_cases earlier : distance m < log.length
  · obtain ⟨a,seen,_⟩ := visits (distance m) (Nat.lt_succ_self _) earlier
    rw [index] at seen
    exact False.elim (fresh (List.mem_reverse.mpr
      (List.mem_map.mpr ⟨_,List.mem_of_getElem? seen,rfl⟩)))
  obtain ⟨same,known⟩ := short (by omega)
  rw [show distance m = log.length by omega]
  exact known

theorem stableRead {t : Bank} {ks : List Loc} {ws : List Word}
    (h : Extends s t) (hit : ks.mapM s = some ws) : ks.mapM t = some ws := by
  induction ks generalizing ws with
  | nil => exact hit
  | cons k ks ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.pure_def] at hit ⊢
    obtain ⟨w,head,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨tail,more,last⟩ := Option.bind_eq_some_iff.mp rest
    rw [h _ _ head,Option.bind_some,ih more,Option.bind_some]
    exact last

theorem gateOperands (ok : Ready x) (verified : check x.file = true)
    (path : Run x.file [] (entry (job m)) (gateStart m) s) :
    (gateArgs m).mapM s = some (gateWords m) ∧ s (.reg 31) = some (.frame 0) ∧
    extract x.file (job m) (gateStart m) (testPC m) (gateArgs m) =
      some (.lt (.num 0) (gateExpr m),testPC m + 4,testPC m + 1) := by
  have ext := beforeGate ok verified path
  simp only [check,Bool.and_eq_true] at verified
  have passed := List.all_eq_true.mp verified.2 m (by cases m <;> decide)
  simp only [gateCheck,Bool.and_eq_true,decide_eq_true_eq] at passed
  exact ⟨stableRead ext passed.2.1,ext _ _ passed.2.2.1,passed.2.2.2⟩

theorem gateMeaning (c : Config n) (book : Book) (live : trading input)
    (env : Inputs) :
    ∃ args, (gateWords (root input)).mapM (fun w =>
      (CodeC10Resolved.decode (job (root input)) w).bind (quantity c book input)) = some args ∧
      eval env args env.scratch (gateExpr (root input)) = total c book input := by
  cases input with
  | deposit a b d => exact ⟨[minted c a b d],rfl,rfl⟩
  | burn q => exact ⟨[(amounts c book q).1,(amounts c book q).2.1,(amounts c book q).2.2],rfl,rfl⟩
  | claimFees _ => exact ⟨[book.basket.a.fees,book.basket.b.fees,book.basket.c.fees],rfl,rfl⟩
  | tolerance _ => contradiction

theorem evaluateGate (ok : Ready x) (verified : check x.file = true)
    (path : Run x.file [] (entry (job (root input))) (gateStart (root input)) s)
    (c : Config n) (book : Book) (live : trading input) (env : Inputs) :
    evaluate x.file c book input env (job (root input)) (gateStart (root input))
      (assertPC input) (gateArgs (root input)) s = some (decide (0 < total c book input)) := by
  obtain ⟨words,_,fork⟩ := gateOperands ok verified path
  obtain ⟨args,provided,price⟩ := gateMeaning c book live env
  simp only [evaluate,arguments,words,provided,assertPC,fork,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,direction,eval,price,CodeQuoteEval.lt_test]
  by_cases pos : 0 < total c book input <;> simp [pos]


/-- An observation at each guard relevant to this public input. The
choice at the actual branch PC is read from the evaluated C10 window.
It may use a fresh analysis bank and arithmetic context at every visit.
The transfer decisions can be hypothetical after assertion failure.
Skipped methods and tolerance updates impose no obligations. -/
structure Decision (x : Loaded) (c : Config n) (book : Book) (input : Input n)
    (choose : Nat → Bool) : Prop where
  comparisons : ∀ i ∈ sites, active input i → ∃ s env,
    Run x.file [] (entry (job (method i))) (start i) s ∧
    evaluate x.file c book input env (job (method i)) (start i) (pc i) (leg i) s =
      some (choose (pc i))
  assertion : trading input → ∃ s env,
    Run x.file [] (entry (job (root input))) (gateStart (root input)) s ∧
    evaluate x.file c book input env (job (root input)) (gateStart (root input))
      (assertPC input) (gateArgs (root input)) s = some (choose (assertPC input))

theorem transfer (ok : Ready x) (verified : check x.file = true)
    (d : Decision x c book input choose) (mem : i ∈ sites) (hit : active input i) :
    choose (pc i) = decide (amount c book input i = 0) := by
  obtain ⟨_,env,path,readout⟩ := d.comparisons i mem hit
  exact Option.some.inj (readout.symm.trans (evaluated ok verified mem path c book hit env))

theorem assertion (ok : Ready x) (verified : check x.file = true)
    (d : Decision x c book input choose) (live : trading input) :
    choose (assertPC input) = decide (0 < total c book input) := by
  obtain ⟨_,env,path,readout⟩ := d.assertion live
  exact Option.some.inj (readout.symm.trans (evaluateGate ok verified path c book live env))

variable {ctx : Context n} {p : Plan n}

theorem accepted (ok : Ready x) (verified : check x.file = true)
    (d : Decision x c book input choose)
    (prepared : prepare c ctx book input = some p) (live : trading input) :
    choose (assertPC input) = true := by
  rw [assertion ok verified d live,decide_eq_true_eq]
  cases input <;> try contradiction
  all_goals
    rw [prepare] at prepared
    split at prepared <;> first | contradiction | simp_all [total]

theorem rejected (ok : Ready x) (verified : check x.file = true)
    (d : Decision x c book input choose) (live : trading input)
    (failed : choose (assertPC input) = false) :
    prepare c ctx book input = none := by
  cases h : prepare c ctx book input with
  | none => rfl
  | some _ => rw [accepted ok verified d h live] at failed; contradiction


/-- Rule out vacuous local hypotheses by independently checking a walk
to each window. These paths in the abstract caller use the assertion's
success edge and fall through all preceding transfers. -/
theorem reached (verified : check f = true) :
    (∀ i ∈ sites, ∃ s, Run f [] (entry (job (method i))) (start i) s) ∧
    (∀ m, ∃ s, Run f [] (entry (job m)) (gateStart m) s) := by
  simp only [check,walks,Bool.and_eq_true,List.all_eq_true] at verified
  obtain ⟨legs,gates⟩ := verified.1.1.1
  exact ⟨fun i h => CodeC10Walk.visit (legs i h) (.start (fun _ _ a => a)),
    fun m => CodeC10Walk.visit (gates m (by cases m <;> decide)) (.start (fun _ _ a => a))⟩

def choices (c : Config n) (book : Book) (input : Input n) (k : Nat) :=
  match sites.find? (fun i => pc i == k) with
  | some i => decide (amount c book input i = 0)
  | none => decide (0 < total c book input)

theorem decisions (ok : Ready x) (verified : check x.file = true)
    (c : Config n) (book : Book) (input : Input n) (env : Inputs) :
    Decision x c book input (choices c book input) := by
  obtain ⟨legs,gates⟩ := reached verified
  constructor
  · intro i mem hit
    obtain ⟨s,path⟩ := legs i mem
    have self : sites.find? (fun a => pc a == pc i) = some i := by
      cases i <;> first | exact False.elim ((by decide : ¬ _ ∈ sites) mem) | rfl
    refine ⟨s,env,path,?_⟩
    rw [choices,self]
    exact evaluated ok verified mem path c book hit env
  · intro live
    obtain ⟨s,path⟩ := gates (root input)
    have missing : sites.find? (fun a => pc a == assertPC input) = none := by
      cases input <;> rfl
    refine ⟨s,env,path,?_⟩
    rw [choices,missing]
    exact evaluateGate ok verified path c book live env

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeRecipes.hub → check x.file = true

theorem verified {files : List Loaded} (good : files.all scan = true) : All files := by
  intro image mem owner
  have h := List.all_eq_true.mp good _ mem
  simpa [scan,owner] using h

end SoraSwap.CodeC10N3xGuards
