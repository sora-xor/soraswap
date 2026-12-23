/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xGuards
import SoraSwap.CodeC10N3xReturn
import SoraSwap.CodeC10N3xObserver

/-!
Tie comparison windows, call-stack histories and service observations to
the same hub image. The event stream is extracted from steps. Only events
in that stream require publication witnesses.
-/
namespace SoraSwap.CodeC10N3xExecution
open CodeRecipes (hub)
open CodeC10Policy (Loaded)
open CodeC10Image (text)
open CodeC10Control (instruction)
open CodeC10N3xTrace (Choices Writes Run entry region location visits)
open CodeC10N3xGuards (Decision)
open CodeC10N3xBatch (Site Visit Reached batch settle expectedPair)
open CodePublicFrame (Names)
open CodeQuoteEval (Table Scales Inputs)
open N3xExecution.Projection

structure Verified (x : Loaded) : Prop where
  ready : CodeC10N3xBatch.Ready x
  trace : CodeC10N3xTrace.Verified x.file
  guards : CodeC10N3xGuards.check x.file = true
  helpers : CodeC10N3xReturn.check x.file = true

def Covered (files : List Loaded) := ∃ x ∈ files, x.file.owner = hub ∧ Verified x
def scan (x : Loaded) := x.file.owner != hub || CodeC10N3xReturn.check x.file

theorem covered {files : List Loaded} (valid : CodeC10Activation.Verified files)
    (plan : CodeC10N3xPlan.Covered files) (paths : CodeC10N3xTrace.All files)
    (windows : CodeC10N3xGuards.All files) (checks : files.all scan = true) : Covered files := by
  obtain ⟨x,mem,owner,ready⟩ := CodeC10N3xBatch.covered valid plan
  exact ⟨x,mem,owner,ready,paths x mem owner,windows x mem owner,
    by simpa [scan,owner] using List.all_eq_true.mp checks x mem⟩

variable {x : Loaded} {n : Nat} {c : Config n} {book : Book} {ctx : Context n}
  {input : Input n} {choose : Choices} {log : Writes} {p : Plan n} {s : CodeFlow.State}

theorem compared (ok : Verified x) (d : Decision x c book input choose) :
    CodeC10N3xTrace.Compared c book choose input := by
  cases input with
  | tolerance => trivial
  | deposit =>
    exact ⟨CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .inA) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .inB) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .inC) (by decide) trivial⟩
  | claimFees =>
    exact ⟨CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .feeA) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .feeB) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .feeC) (by decide) trivial⟩
  | burn =>
    exact ⟨CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .outA) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .outB) (by decide) trivial,
      CodeC10N3xGuards.transfer ok.ready ok.guards d (i := .outC) (by decide) trivial⟩

theorem gate (ok : Verified x) (d : Decision x c book input choose)
    (prep : prepare c ctx book input = some p) :
    CodeC10N3xTrace.accepted choose input = true := by
  cases input with
  | tolerance => rfl
  | _ => exact CodeC10N3xGuards.accepted ok.ready ok.guards d prep trivial

/-- A path includes the invocation of each private function, its
nested steps and the actual return to the continuation. -/
def Normal (x : Loaded) (input : Input n) (choose : Choices) (log : Writes) :=
  ∃ k, Run (text x.file) choose (entry input) ⟨k,[]⟩ log ∧ instruction (text x.file) k = .ret

theorem sequence (ok : Verified x) (d : Decision x c book input choose)
    (path : Normal x input choose log) (ctx : Context n) :
    CodeC10N3xTrace.accepted choose input = true ∧ log = visits c ctx book input := by
  obtain ⟨_,run,done⟩ := path
  exact CodeC10N3xTrace.complete ok.trace (compared ok d) run done ctx

theorem prefixOf (ok : Verified x) (d : Decision x c book input choose)
    (path : Run (text x.file) choose (entry input) s log) (ctx : Context n) :
    List.IsPrefix log (visits c ctx book input) :=
  (CodeC10N3xTrace.partialWrites ok.trace (compared ok d) path ctx).1

theorem zero (ok : Verified x) (d : Decision x c book input choose)
    (live : CodeC10N3xGuards.trading input) (empty : CodeC10N3xGuards.total c book input = 0)
    (ctx : Context n) :
    prepare c ctx book input = none ∧ (∀ u out,
      Run (text x.file) choose (entry input) u out → out = []) ∧
      ∀ out, ¬ Normal x input choose out := by
  have fail := CodeC10N3xGuards.assertion ok.ready ok.guards d live
  simp only [empty,show decide (0 < (0 : Nat)) = false from rfl] at fail
  have denied : CodeC10N3xTrace.accepted choose input = false := by
    cases input <;> first | contradiction | exact fail
  exact ⟨CodeC10N3xGuards.rejected ok.ready ok.guards d live fail,
    fun _ _ path => (CodeC10N3xTrace.partialWrites ok.trace (compared ok d) path ctx).2 denied,
    fun _ normal => Bool.false_ne_true (denied.symm.trans (sequence ok d normal ctx).1)⟩

/-- Every prepared input has guard witnesses and a balanced graph path
with precisely the predicted writes. Existence does not model whether
a concrete host permits the intermediate services. -/
theorem realizable (ok : Verified x) (prep : prepare c ctx book input = some p) :
    ∃ choice, Decision x c book input choice ∧ Normal x input choice (visits c ctx book input) := by
  suffices ∃ choice, Decision x c book input choice ∧
      CodeC10N3xReturn.Reaches (text x.file) choice (entry input) [] by
    obtain ⟨choice,d,k,out,path,ret⟩ := this
    have normal : Normal x input choice out := ⟨k,path,ret⟩
    exact ⟨choice,d,(sequence ok d normal ctx).2 ▸ normal⟩
  by_cases main : region (entry input) = true
  · let env : Inputs := ⟨fun _ => 0,fun _ => false,fun _ => none,fun _ _ => 0⟩
    have d := CodeC10N3xGuards.decisions ok.ready ok.guards c book input env
    have eq := CodeC10N3xTrace.predicted (compared ok d) main ctx
    rw [gate ok d prep,CodeC10N3xTrace.guarded] at eq
    exact ⟨_,d,CodeC10N3xReturn.finish ok.trace ok.helpers (CodeC10N3xTrace.entrypoint ok.trace input).2
      main (congrArg Prod.snd eq) .initial⟩
  · cases input with
    | tolerance =>
      refine ⟨_,⟨?_,?_⟩,CodeC10N3xReturn.tolerance ok.helpers⟩
      · intro i _ hit
        cases i <;> contradiction
      · intro live
        contradiction
    | _ => contradiction

def resolve (e : Nat × Nat) :=
  CodeC10N3xBatch.sites.find? fun i => decide (location i = e)

theorem resolved (i : Site) : resolve (location i) = some i := by
  cases i <;> decide +kernel

theorem unique {i j : Site} (equal : location i = location j) : i = j := by
  exact Option.some.inj ((resolved i).symm.trans ((congrArg resolve equal).trans (resolved j)))

variable {α β : Type} {values : Site → Visit α} {names : Names n} {scope : String}
  {l m : Ledger.State n} {sc : Nat → Option Nat} {scratch : Table} {depth : Nat}

def readback (x : Loaded) (values : Site → Visit α) (e : Nat × Nat) :=
  (resolve e).bind (CodeC10N3xBatch.read x values)

def Observed (x : Loaded) (names : Names n) (c : Config n) (ctx : Context n)
    (book : Book) (input : Input n) (scope : String) (log : Writes) (values : Site → Visit α) :=
  ∀ i, location i ∈ log → Reached x names c ctx book input scope i (values i)

theorem readVisits (x : Loaded) (values : Site → Visit α) (sites : List Site) :
    (sites.map location).map (readback x values) = sites.map (CodeC10N3xBatch.read x values) := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [readback,resolved]

/-- Read just the observed prefix. No assumption on skipped or later
publications, or on the success of the ledger batch, is necessary. -/
theorem prefixPackets (ok : Verified x) (d : Decision x c book input choose)
    (prep : prepare c ctx book input = some p)
    (run : Run (text x.file) choose (entry input) s log)
    (hit : Observed x names c ctx book input scope log values) :
    log.length ≤ p.ops.length ∧ log.map (readback x values) =
      (p.ops.take log.length).map (expectedPair names scope) := by
  have small := prefixOf ok d run ctx
  have same : log = ((batch c ctx book input).take log.length).map (location ∘ Prod.fst) := by
    obtain ⟨tail,eq⟩ := small
    rw [List.map_take,← List.map_map,← visits,← eq,List.take_left]
  rw [← CodeC10N3xBatch.lines prep]
  constructor
  · simpa [visits] using small.length_le
  · rw [← List.map_take]
    conv => lhs; arg 2; rw [same]
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    rintro ⟨i,op⟩ member
    have here : location i ∈ log := by
      rw [same]
      exact List.mem_map_of_mem member
    simp only [Function.comp_apply,readback,resolved,Option.bind_some]
    exact CodeC10N3xBatch.both (List.mem_of_mem_take member) (hit i here)

theorem delivered (ok : Verified x) (d : Decision x c book input choose)
    (prep : prepare c ctx book input = some p) (path : Normal x input choose log)
    (hit : Observed x names c ctx book input scope log values) :
    log.length = p.ops.length ∧ log.map (readback x values) =
      p.ops.map (expectedPair names scope) := by
  have len : log.length = p.ops.length := by
    rw [(sequence ok d path ctx).2,← CodeC10N3xBatch.lines prep]
    simp [visits]
  obtain ⟨_,run,_⟩ := path
  exact ⟨len,by simpa [len] using (prefixPackets ok d prep run hit).2⟩

theorem executed (ok : Verified x) (precision : Scales c sc)
    (ran : settle x.file c ctx book l sc scratch depth input = some (p,m))
    (d : Decision x c book input choose) (path : Normal x input choose log)
    (hit : Observed x names c ctx book input scope log values) :
    Ledger.run ctx.auth l p.ops = some m ∧ log = visits c ctx book input ∧
      log.map (readback x values) = p.ops.map (expectedPair names scope) := by
  rw [CodeC10N3xBatch.agrees ok.ready precision] at ran
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  exact ⟨posted,(sequence ok d path ctx).2,(delivered ok d prep path hit).2⟩

/-- A successful modeled settlement has witnesses in all three
relations. The observers use independently reached symbolic banks. -/
theorem witnessed (ok : Verified x) (precision : Scales c sc)
    (ran : settle x.file c ctx book l sc scratch depth input = some (p,m))
    (names : Names n) (scope : String) :
    Ledger.run ctx.auth l p.ops = some m ∧
      ∃ choice out, ∃ v : Site → Visit CodeSelection.Expr,
        Decision x c book input choice ∧ Normal x input choice out ∧
        Observed x names c ctx book input scope out v ∧ out = visits c ctx book input ∧
        out.map (readback x v) = p.ops.map (expectedPair names scope) := by
  rw [CodeC10N3xBatch.agrees ok.ready precision] at ran
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  obtain ⟨choice,d,path⟩ := realizable ok prep
  obtain ⟨v,obs⟩ := CodeC10N3xObserver.reached ok.ready names c ctx book input scope
  have hit : Observed x names c ctx book input scope (visits c ctx book input) v := fun i _ => obs i
  exact ⟨posted,choice,_,v,d,path,hit,rfl,(delivered ok d prep path hit).2⟩

theorem independent (ok : Verified x) (precision : Scales c sc)
    (ran : settle x.file c ctx book l sc scratch depth input = some (p,m))
    (d : Decision x c book input choose) (path : Normal x input choose log)
    (hit : Observed x names c ctx book input scope log values)
    {choice : Choices} {out : Writes} {alt : Site → Visit β}
    (other : Decision x c book input choice) (second : Normal x input choice out)
    (obs : Observed x names c ctx book input scope out alt) (newScratch : Table) (newDepth : Nat) :
    settle x.file c ctx book l sc newScratch newDepth input = some (p,m) ∧
      log = out ∧ log.map (readback x values) = out.map (readback x alt) := by
  obtain ⟨_,a,b⟩ := executed ok precision ran d path hit
  obtain ⟨_,u,v⟩ := executed ok precision ran other second obs
  exact ⟨(CodeC10N3xBatch.agrees ok.ready precision).trans
    ((CodeC10N3xBatch.agrees ok.ready precision).symm.trans ran),a.trans u.symm,b.trans v.symm⟩

theorem once (ok : Verified x) (d : Decision x c book input choose)
    (run : Run (text x.file) choose (entry input) s log) (ctx : Context n) :
    log.Nodup := by
  apply List.Nodup.sublist (prefixOf ok d run ctx).sublist
  cases input <;>
    simp only [visits,batch,CodeC10N3xBatch.send,N3xLedger.move] <;>
    repeat' first | split
  all_goals simp +decide [location,CodeC10N3xBatch.card]

end SoraSwap.CodeC10N3xExecution
