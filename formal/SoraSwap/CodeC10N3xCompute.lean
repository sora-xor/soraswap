/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xAmounts

/-!
Extract the C10 arithmetic between the private N3x input and output
windows. The labels in CodeQuoteTable name expressions, call results
and fields. The physical addresses here come exclusively from C10.
For mint and redemption the extraction stops just before the first
output store sequence and reads the same locals as CodeC10N3xAmounts.
-/
namespace SoraSwap.CodeC10N3xCompute
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeQuoteIR
open CodeQuoteMachine (Step service merge)
open CodeQuoteTable (program ensure)
open CodeQuoteCalls (Order)
open CodeC10N3xAmounts (localResult writesBegin)

/-- Physical entries paired with the logical identifiers of the quote
programs. Only these eleven functions may occur as call targets. -/
def roots : List (Nat × Nat) :=
  [(26,26),(189,136),(1242,1241),(1305,1304),(1402,1401),(1837,1909),
   (1964,2038),(2580,2750),(2651,2821),(2928,3132),(3028,3232)]

def calls : List (Nat × Nat) :=
  [(1258,1257),(1266,1265),(1291,1290),(1872,1944),(1887,1959),(1909,1981),
   (1985,2063),(2028,2110),(2043,2131),(2058,2152),(2151,2253),(2164,2272),
   (2177,2291),(2194,2314),(2209,2335),(2224,2356),(2247,2385),(2293,2438),
   (2301,2452),(2357,2518),(2628,2798),(2670,2842),(2718,2891),(2726,2902),
   (2755,2934),(2772,2956),(2792,2979),(2809,3001),(2829,3024),(2846,3046)]

/-- Logical field, schema and number identifiers paired with physical
literal slots. Slot 8 is used only for the opaque failure descriptor. -/
def literals : List (Nat × Nat) :=
  [(2,2),(3,3),(4,4),(5,5),(6,6),(8,8),(13,13),(20,15),(22,17),(23,18),
   (24,19),(25,20),(26,21),(27,22),(28,23),(29,24),(50,35),(51,36),(53,38),
   (55,39),(59,43),(62,45),(63,46),(64,47),(65,48),(66,49),(75,54),(83,60)]

def typed (f : File) (a : CodeData.Field) :=
  match literals.lookup a.index,literals.lookup a.schema with
  | some key,some tag =>
    decide (CodeData.layout a ∈ StateLayout.fields f.owner ∧
      schema a.index = some a.schema ∧ CodeC10Literals.stateKey f key a.name ∧
      CodeC10Literals.schema f tag (if a.ty = AssetABI.Kind.integer then 0 else CodeData.fieldType a.ty))
  | _,_ => false

def numeric (f : File) (a : Nat × NumericScalar.Scalar) :=
  (literals.lookup a.1).any fun i => decide (CodeC10Literals.numeric f i a.2)

def ordinary (file : File) (f : Shape) (s : State) : CodeC10Word.Inst → Option State
  | .store src base n => do
    guard (0 ≤ n)
    let off := n.toNat
    match s.reg base with
    | .frame a =>
      guard (within f (a+off) 1)
      return {s with stack := (a+off,s.reg src)::s.stack}
    | .output => store f s .output off (s.reg src)
    | _ => none
  | .immediate 0x30 r base n => do
    guard (0 ≤ n)
    let off := n.toNat
    match s.reg base with
    | .frame a =>
      guard (within f (a+off) 1)
      return s.set r (get s.stack (a+off))
    | w => return s.set r (← load f s w off)
  | .literal 0x34 r index => do
    let (id,_) ← literals.find? (fun p => p.2 == index)
    return s.set r (.literal id)
  | .literal 0x35 r index => do
    return s.set r (.immediate (← CodeC10Literals.scalar file index))
  | .immediate 0x20 r base n => do
    return s.set r (← plus (s.reg base) (CodeC10Word.bits n (2^64)))
  | .immediate 0x23 r x 1 => do
    match s.reg x with
    | .immediate 0 => return s.set r (.immediate 1)
    | .immediate 1 => return s.set r (.immediate 0)
    | .value e =>
      guard e.boolean
      return s.set r (.negated e)
    | _ => none
  | _ => none

def branch (ins : CodeC10Word.Inst) (i dst : Nat) (s : State) : Option Step := do
  let .branch op x 0 _ := ins | none
  guard (op == 0x40 || op == 0x41)
  let yes := if op == 0x41 then dst else i+1
  let no := if op == 0x41 then i+1 else dst
  match s.reg x with
  | .immediate n => return .next (if n = 0 then no else yes) s
  | .value e =>
    guard e.boolean
    return .fork e yes no s
  | .negated e => return .fork e no yes s
  | _ => none

def localExpr (f : Shape) (s : State) (o : Order) (i : Nat) : Option Expr :=
  match localResult o i with
  | .reg r => (s.reg r).expr
  | .stack off => (get s.stack (top-f.bytes+off)).expr
  | _ => none

def window (f : Shape) : Option Order :=
  match f.root with
  | 2038 => some .mint
  | 2821 => some .burn
  | _ => none

def step (file : File) (f : Shape) (i : Nat) (s : State) : Option Step := do
  guard (i < (text file).size)
  if let some o := window f then
    if i = writesBegin o then
      guard (decide (s.reg 31 = .frame (top - f.bytes) ∧ get s.stack (top-f.bytes+16) = .output))
      return .stop (.done (← (List.range o.size).mapM (localExpr f s o)))
  let ins ← CodeC10Word.decode (CodeFlow.fetch (text file) i)
  match CodeC10Control.project i ins with
  | .bad | .halt => none
  | .jump dst => return .next dst s
  | .next => return .next (i+1) (← ordinary file f s ins)
  | .branch dst => branch ins i dst s
  | .call dst => CodeQuoteMachine.call f s (← calls.lookup i) (← roots.lookup dst)
  | .ret =>
    guard (window f).isNone
    return .stop (.done (← returned f s))
  | .host 4 => return .stop .abort
  | .host op => return .next (i+1) (s.host (← service s op))

def trace (file : File) (f : Shape) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,i,s => do
    match ← step file f i s with
    | .next j t => trace file f fuel j t
    | .fork e j k t => return merge e (← trace file f fuel j t) (← trace file f fuel k t)
    | .invoke dest size args t =>
      return .invoke (← calls.lookup i) dest size args (← trace file f fuel (i+1) t)
    | .stop p => return p

def extract (file : File) (pc : Nat) : Option Program := do
  let f ← shape (← roots.lookup pc)
  guard (decide (CodeC10Word.decode (CodeFlow.fetch (text file) pc) =
    some (.immediate 0x20 31 31 (-(f.bytes : Int)))))
  trace file f 500 pc initial

/-- CS1 counts type nodes. A tuple contributes a root in addition to
its quantity leaves. The private return table contains only the leaves. -/
def abi (file : File) (p : Nat × Nat) :=
  match shape p.2 with
  | none => false
  | some sh =>
    let a := {sh with root := p.1}
    let flat := CodeC10Literals.callable file a
    let tuple := fun (args : List NoritoChecksum.Bytes) =>
      let root := (1 : UInt8) :: NoritoChecksum.little 4 sh.results
      CodeC10Literals.callable file {a with results := sh.results+1}
        args (root :: List.replicate sh.results [5,2])
    match p.1 with
    | 26 => flat [] [[6]]
    | 189 => flat [[5,8]] [[5,0]]
    | 1242 => flat [[5,2],[5,8]] [[5,2]]
    | 1305 => flat [[5,2],[5,0],[5,0]] [[5,2]]
    | 1402 => flat [[5,2],[5,0]] [[5,2]]
    | 1837 | 2928 => flat [[5,0],[5,0],[5,0]] [[5,0]]
    | 1964 => tuple [[5,2],[5,2],[5,2]]
    | 2580 => tuple [[5,2],[5,2],[5,2],[5,0],[5,0]]
    | 2651 => tuple [[5,2]]
    | 3028 => flat [[5,2]] [[5,0]]
    | _ => false

def check (file : File) :=
  CodeQuoteLiterals.fields.all (typed file) && CodeQuoteLiterals.numbers.all (numeric file) &&
  roots.all (abi file) && roots.all fun p => decide (extract file p.1 = some (program p.2))

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

structure Verified (file : File) : Prop where
  fields : ∀ a ∈ CodeQuoteLiterals.fields, typed file a = true
  numbers : ∀ a ∈ CodeQuoteLiterals.numbers, numeric file a = true
  signatures : ∀ p ∈ roots, abi file p = true
  programs : ∀ p ∈ roots, extract file p.1 = some (program p.2)

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeRecipes.hub → Verified x.file

theorem verified {files : List Loaded} (ok : files.all scan = true) : All files := by
  intro x mem owner
  have h := List.all_eq_true.mp ok _ mem
  simp only [scan,owner,bne_self_eq_false,Bool.false_or,check,Bool.and_eq_true,
    List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

/-! Evaluate extracted bodies under the existing exact 10⁻²⁸ quantity
and integer model. All recursive calls resolve through the C10 program
table. The initial scratch contents are arbitrary. -/
open CodeQuoteEval (Inputs Call Table tick unitOf scaleOf execute eval context Scales put
  equal_test le_test lt_test flag_test apply_some apply_if)
open CodeQuoteHelpers (ite_and exact_floor largestGap)
open CodeQuoteTerms (outputs first second third inside proceeds allowed net)
open N3x (fee contribution)
open N3xExecution.Projection (Config Context Book)

def resolve (label : Nat) := roots.find? fun p => p.2 == label

/-- All physical function PCs, result sites and pointer slots have
one-to-one names. Label lookup is the inverse of physical dispatch. -/
def bijective (table : List (Nat × Nat)) :=
  (table.map Prod.fst).Nodup ∧ (table.map Prod.snd).Nodup

theorem labels : bijective roots ∧ bijective calls ∧ bijective literals := by
  unfold bijective
  decide +kernel

theorem address {pc label : Nat} (hit : roots.lookup pc = some label) :
    resolve label = some (pc,label) := by
  have inv : roots.all (fun p => decide (resolve p.2 = some p)) = true := by decide +kernel
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  exact of_decide_eq_true (List.all_eq_true.mp inv (pc,label) (by rw [eq]; simp))

def arity (label : Nat) : Option Nat := do
  let _ ← resolve label
  return (← shape label).args

def run (file : File) (e : Inputs) : Nat → Call
  | 0,_,_ => none
  | d+1,label,args => do
    let p ← resolve label
    guard (arity label = some args.length)
    execute e (run file e d) args (← extract file p.1) e.scratch

variable {file : File} {e : Inputs} {pc count : Nat} {args : List Nat}

theorem unfoldRun (ok : Verified file) (d : Nat)
    (n : arity pc = some count) (size : args.length = count) :
    run file e (d+1) pc args = execute e (run file e d) args (program pc) e.scratch := by
  cases hit : resolve pc with
  | none => simp [arity,hit] at n
  | some p =>
    have eq : p.2 = pc := by unfold resolve at hit; simpa using List.find?_some hit
    have body := ok.programs p (List.mem_of_find?_eq_some hit)
    simp [run,hit,n,size,guard,body,eq]

/- The simplifications follow CodeQuoteHelpers, CodeQuoteTerms and
CodeQuoteViews, now unfolding the C10 evaluator at each call. -/
theorem initialized (ok : Verified file) (e : Inputs) (d : Nat) :
    run file e (d+1) 26 [] = if e.field 4 = 1 then some [0] else none := by
  rw [unfoldRun (count := 0) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.initialized,ensure,execute,eval,equal_test]

theorem scale (ok : Verified file) (e : Inputs) (d a : Nat) :
    run file e (d+1) 136 [a] = if e.readable a then some [scaleOf e a] else none := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  cases h : e.scale a <;>
    simp [program,CodeQuoteTable.scale,ensure,execute,eval,flag_test,scaleOf,h]

theorem charge (ok : Verified file) (e : Inputs) (d q rate sc : Nat) :
    run file e (d+1) 1304 [q,rate,sc] = some [fee q rate (tick sc)] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  rfl

theorem floorAt (ok : Verified file) (e : Inputs) (d q sc : Nat) :
    run file e (d+1) 1401 [q,sc] = some [Pricing.down q 1 (tick sc)] := by
  rw [unfoldRun (count := 2) ok _ (by decide) rfl]
  rfl

theorem gap (ok : Verified file) (e : Inputs) (d qty total target : Nat) :
    run file e (d+1) 3132 [qty,total,target] = some [N3x.gap qty total target] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  rfl

theorem units (ok : Verified file) (e : Inputs) (d q : Nat) :
    run file e (d+1) 3232 [q] = some [q] := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  rfl

theorem largest (ok : Verified file) (e : Inputs) (d x y z : Nat) :
    run file e (d+2) 1909 [x,y,z] = some [largestGap e x y z] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.largest,CodeQuoteTable.intSum,execute,eval,gap ok,apply_some,put,largestGap]

theorem leg (ok : Verified file) (e : Inputs) (d reserve q total sc rate : Nat) :
    let gross := Pricing.down (reserve*q) total (tick sc)
    run file e (d+2) 2750 [reserve,q,total,sc,rate] =
      some [contribution gross rate (tick sc),fee gross rate (tick sc)] := by
  intro gross
  rw [unfoldRun (count := 5) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.leg,execute,eval,charge ok,apply_some,put,gross,contribution]

theorem depositFee (ok : Verified file) (e : Inputs) (d q asset : Nat) :
    run file e (d+2) 1241 [q,asset] =
      if e.readable asset ∧ unitOf e asset ∣ q then some [fee q (e.field 50) (unitOf e asset)]
      else none := by
  rw [unfoldRun (count := 2) ok _ (by decide) rfl]
  rw [ite_and]
  simp [program,CodeQuoteTable.depositFee,ensure,execute,eval,scale ok,apply_if,
    floorAt ok,equal_test,exact_floor,charge ok,apply_some,put,unitOf]
  rfl

theorem redemption (ok : Verified file) (e : Inputs) (d q : Nat) :
    run file e (d+3) 2821 [q] =
      if e.field 4 = 1 ∧ 0 < e.field 2 ∧ 0 < q ∧ q ≤ e.field 2 ∧
          e.readable (e.field 22) ∧ unitOf e (e.field 22) ∣ q ∧
          e.readable (e.field 24) ∧ e.readable (e.field 25) ∧ e.readable (e.field 26)
      then some (outputs e q) else none := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  simp only [ite_and]
  simp +instances [program,CodeQuoteTable.redemption,ensure,execute,eval,initialized ok,
    apply_if,apply_some,lt_test,le_test,equal_test,scale ok,floorAt ok,leg ok,put,exact_floor,unitOf]
  rfl

open CodeQuoteIR (Expr)

theorem finish (ok : Verified file) (e : Inputs) (d x y z : Nat) (t : Table) :
    execute e (run file e (d+2)) [x,y,z] (CodeQuoteTable.finish first second third) t =
      if e.readable (e.field 22)
      then some (proceeds e x y z (t 2110 0) (t 2131 0) (t 2152 0)) else none := by
  simp [CodeQuoteTable.finish,CodeQuoteTable.sum,first,second,third,execute,eval,
    scale ok,apply_if,apply_some,floorAt ok,put]
  rfl

theorem target (ok : Verified file) (e : Inputs) (d x y z : Nat) (t : Table) :
    execute e (run file e (d+2)) [x,y,z] (CodeQuoteTable.target first second third) t =
      if inside e (x-t 2110 0) (y-t 2131 0) (z-t 2152 0) ∧ e.readable (e.field 22)
      then some (proceeds e x y z (t 2110 0) (t 2131 0) (t 2152 0)) else none := by
  rw [ite_and]
  simp +instances [CodeQuoteTable.target,ensure,CodeQuoteTable.intSum,execute,units ok,
    largest ok,apply_some,finish ok,eval,le_test,equal_test,put]
  simp +instances [first,second,third,eval,put]
  simp +instances [inside,allowed]

theorem issuance (ok : Verified file) (e : Inputs) (d x y z : Nat) :
    run file e (d+3) 2038 [x,y,z] =
      if e.field 4 = 1 ∧
          (e.readable (e.field 24) ∧ unitOf e (e.field 24) ∣ x) ∧
          (e.readable (e.field 25) ∧ unitOf e (e.field 25) ∣ y) ∧
          (e.readable (e.field 26) ∧ unitOf e (e.field 26) ∣ z) ∧
          x ≤ N3x.cap ∧ y ≤ N3x.cap ∧ z ≤ N3x.cap ∧
          e.field 27 + e.field 28 + e.field 29 + net e x 24 + net e y 25 + net e z 26 ≤ N3x.cap ∧
          inside e (net e x 24) (net e y 25) (net e z 26) ∧ e.readable (e.field 22)
      then some (CodeQuoteTerms.minted e x y z) else none := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  simp +instances [program,CodeQuoteTable.mint,ensure,CodeQuoteTable.sum,execute,eval,
    initialized ok,depositFee ok,apply_if,apply_some,put,le_test,← first.eq_def,← second.eq_def,
    ← third.eq_def,target ok,← ite_and]
  rfl

open N3xExecution.Projection
open CodeQuoteViews (flag_one burn deposit balance)

variable {n : Nat} {c : Config n} {sc : Nat → Option Nat}

theorem burnTerms (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d q : Nat) :
    run file (context c ctx s sc t) (d+3) 2821 [q] = (quoteAssets c ctx s q).map (burn c s q) := by
  rw [redemption ok]
  simp +instances [context,unitOf,scaleOf,precision.a,precision.b,precision.third,precision.token,
    flag_one,quoteAssets,scales,apply_ite (Option.map _),and_assoc,and_left_comm,and_comm,
    CodeQuoteTerms.outputs,CodeQuoteTerms.chargeOut,CodeQuoteTerms.payout,CodeQuoteTerms.gross]
  rfl

theorem mintTerms (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d x y z : Nat) :
    run file (context c ctx s sc t) (d+3) 2038 [x,y,z] =
      (quoteMint c ctx s x y z).map (deposit c x y z) := by
  rw [issuance ok,balance precision]
  simp +instances [context,unitOf,scaleOf,precision.a,precision.b,precision.third,precision.token,
    flag_one,quoteMint,scales,apply_ite (Option.map _),and_assoc,and_left_comm,and_comm,
    CodeQuoteTerms.minted,CodeQuoteTerms.proceeds,CodeQuoteTerms.tax,CodeQuoteTerms.net,
    deposit,minted,N3x.netIn,N3x.weight,N3x.contribution,Nat.add_assoc]

open CodeQuotePlan (Request)
open CodeC10N3xAmounts (response Computes Helper Enter localValues)

def calculate (file : File) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (r : Request) : Option (List Nat) := do
  let label ← roots.lookup (CodeC10N3xAmounts.target r.order)
  run file (context c ctx s sc t) (d+3) label r.args

/-- Equality includes the rejection branches, all fees and all payouts.
The boundary is the exact arithmetic and read semantics of CodeQuoteEval,
including a consistent state snapshot and matching asset scales. -/
theorem agreement (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d : Nat) (r : Request) :
    calculate file c ctx s sc t d r =
      response c ctx s (CodeC10N3xAmounts.target r.order) r.args := by
  cases r with
  | deposit x y z => exact mintTerms ok precision ctx s t d x y z
  | burn q => exact burnTerms ok precision ctx s t d q

/-- Read the independent tags assigned by the epilogue proof using the
computed local expressions. Failed calls and absent slots have no value. -/
def meaning (values : Option (List Nat)) : CodeFacts.Word → Option Nat
  | .pair .output (.num i) => values.bind (fun xs => xs[i]?)
  | _ => none

theorem computes (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d : Nat) {r : Request} {o : Order} {child : CodeFacts.Bank}
    (plan : Helper file o) (input : Enter file o child) (order : r.order = o) :
    Computes c ctx s o r child (meaning (calculate file c ctx s sc t d r)) := by
  intro args out given hit
  have exactArgs := CodeC10N3xAmounts.arguments order _ (plan.args _ input).2
  have eq := Option.some.inj (given.symm.trans exactArgs)
  subst args o
  rw [agreement ok precision,hit]
  cases r with
  | deposit x y z =>
    change (quoteMint c ctx s x y z).map (deposit c x y z) = some out at hit
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    rfl
  | burn q =>
    change (quoteAssets c ctx s q).map (burn c s q) = some out at hit
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    rfl

end SoraSwap.CodeC10N3xCompute
