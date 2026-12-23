/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xExecution

/-!
A single path through the symbolic caller. Drive all comparison and
selection windows from one initial bank by C10 step, without replacing
unknowns between instructions. Calls have their existing ABI summaries.
-/
namespace SoraSwap.CodeC10N3xCaller
open CodeC10N3xGuards (Method method job testPC gateStart pc start root trading active amount
  gateArgs leg evaluate Decision)
open CodeC10N3xBatch (Site card Visit Reached expectedPair)
open CodeC10N3xTrace (Run Choices Writes location record region)
open CodeC10N3xExecution (Verified Observed readback Normal)
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Control (instruction)
open CodeC10Values (initial step next)
open CodeFlow (edges)
open CodeFacts (Bank)
open CodePublicFrame (Names)
open N3xExecution.Projection

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

structure Mask where
  m : Method
  a : Bool
  b : Bool
  d : Bool
  deriving DecidableEq

def masks : List Mask :=
  [Method.burn,.claim,.deposit].flatMap fun m =>
    [true,false].flatMap fun a => [true,false].flatMap fun b =>
      [true,false].map fun d => ⟨m,a,b,d⟩

def first : Method → Nat
  | .burn => 314
  | .claim => 712
  | .deposit => 933

def lastPC : Method → Nat
  | .burn => 615
  | .claim => 837
  | .deposit => 1241

def choice (r : Mask) (i : Nat) :=
  let k := first r.m
  if i = k then r.a else if i = k+38 then r.b else if i = k+76 then r.d else true

def skipped (k : Nat) (skip : Bool) (i : Nat) := skip && k < i && i < k+35

def path (r : Mask) :=
  let a := (job r.m).root
  let k := first r.m
  let g := testPC r.m
  (List.range' (a+1) (lastPC r.m-a)).filter fun i =>
    !((g < i && i < g+4) || skipped k r.a i || skipped (k+38) r.b i || skipped (k+76) r.d i)

/-- Check both the physical successor and the symbolic step.
At a call the symbolic successor is the continuation. -/
def follows (f : File) (r : Mask) (i j : Nat) :=
  let ins := instruction (text f) i
  region i && (edges i ins).contains j &&
    match ins with
    | .branch d => j == if choice r i then d else i+1
    | .call _ => j == i+1
    | _ => true

def chain (f : File) (r : Mask) (i : Nat) : List Nat → Bool
  | [] => decide (instruction (text f) i = .ret)
  | j :: js => follows f r i j && chain f r j js

def events (f : File) (xs : List Nat) :=
  xs.flatMap fun i => record i (instruction (text f) i)

def row (f : File) (r : Mask) :=
  let a := (job r.m).root
  let xs := path r
  let log := events f (a::xs)
  decide (instruction (text f) a = .next) && xs.head? == some (a+1) &&
    chain f r a xs &&
    CodeC10Walk.walk f [] (lastPC r.m) (a+1) initial xs.tail &&
    xs.contains (gateStart r.m) &&
    (CodeC10N3xGuards.sites.all fun i => method i != r.m || xs.contains (start i)) &&
    CodeC10N3xBatch.sites.all fun i =>
      !log.contains (location i) ||
        (method i == r.m && xs.contains (CodeC10Origin.start (card i)))

def check (f : File) := masks.all (row f)

variable {n : Nat} {x : Loaded} {f : File} {r : Mask} {i j a : Nat}
  {xs : List Nat} {log : Writes} {s : Bank}

theorem advance (ok : Verified x) (live : a < (text x.file).size) (main : region a = true)
    (go : follows x.file r i j = true)
    (run : Run (text x.file) (choice r) a ⟨i,[]⟩ log) :
    Run (text x.file) (choice r) a ⟨j,[]⟩
      (log ++ record i (instruction (text x.file) i)) := by
  simp only [follows,Bool.and_eq_true,List.contains_iff_mem] at go
  by_cases call : ∃ d, instruction (text x.file) i = .call d
  · obtain ⟨d,h⟩ := call
    have addr : j = i+1 := by simpa [h] using go.2
    subst j
    have safe : i < (text x.file).size ∧ region i = true :=
      (run.prefixInfo ok.trace.valid live main).1
    have entered := run.more (.enter h) (by simp [CodeC10N3xTrace.Follows,
      CodeC10N3xTrace.outcome,h])
    obtain ⟨_,out,there,done⟩ := CodeC10N3xReturn.witness
      (CodeC10N3xReturn.helpers ok.helpers safe.1 safe.2 h) [i+1] (Or.inl (by simp)) entered
    have left := there.more (.leave done) (by simp [CodeC10N3xTrace.Follows])
    have eq := (entered.prefixInfo ok.trace.valid live main).2.symm.trans
      (left.prefixInfo ok.trace.valid live main).2
    have same := List.append_cancel_right (congrArg Prod.fst eq)
    exact same.symm ▸ left
  · apply run.more (.ordinary (fun d h => call ⟨d,h⟩) go.1.2)
    intro _ d h
    change instruction (text x.file) i = .branch d at h
    simpa [h] using go.2

theorem balanced (ok : Verified x) (live : a < (text x.file).size) (main : region a = true)
    (go : chain x.file r i xs = true) (run : Run (text x.file) (choice r) a ⟨i,[]⟩ log) :
    ∃ k, Run (text x.file) (choice r) a ⟨k,[]⟩ (log ++ events x.file (i::xs)) ∧
      instruction (text x.file) k = .ret := by
  induction xs generalizing i log with
  | nil =>
    simp only [chain,decide_eq_true_eq] at go
    exact ⟨_,by simpa [events,go,record] using run,go⟩
  | cons j xs ih =>
    rw [chain,Bool.and_eq_true] at go
    simpa [events] using ih go.2 (advance ok live main go.1 run)

def track (f : File) : List Nat → Bank → List (Nat × Bank)
  | [],_ => []
  | i::xs,s => (i,s)::track f xs (step f [] i s)

theorem stateAt {goal : Nat} (go : CodeC10Walk.walk f [] goal i s xs = true)
    (run : CodeC10Values.Run f [] a i s) (mem : j ∈ i::xs) :
    ∃ bank, (j,bank) ∈ track f (i::xs) s ∧ CodeC10Values.Run f [] a j bank := by
  induction xs generalizing i s with
  | nil =>
    have eq : j = i := by simpa using mem
    exact ⟨s,by simp [track,eq],eq.symm ▸ run⟩
  | cons k xs ih =>
    rcases List.mem_cons.mp mem with eq | later
    · exact ⟨s,by simp [track,eq],eq.symm ▸ run⟩
    · rw [CodeC10Walk.walk,Bool.and_eq_true,List.contains_iff_mem] at go
      obtain ⟨bank,hit,path⟩ := ih go.2 (.more run go.1 (fun _ _ h => h)) later
      exact ⟨bank,List.mem_cons_of_mem _ hit,path⟩

structure Certified (x : Loaded) : Prop extends Verified x where
  paths : check x.file = true

def Covered (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ Certified x

def scan (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

theorem covered {files : List Loaded} (ready : CodeC10N3xExecution.Covered files)
    (checks : files.all scan = true) : Covered files := by
  obtain ⟨x,mem,owner,ok⟩ := ready
  exact ⟨x,mem,owner,ok,by simpa [scan,owner] using List.all_eq_true.mp checks x mem⟩

def history (f : File) (r : Mask) := track f (path r) initial

def writes (f : File) (r : Mask) := events f ((job r.m).root :: path r)

structure Route (x : Loaded) (r : Mask) : Prop where
  control : chain x.file r (job r.m).root (path r) = true
  reached : ∀ k ∈ path r, ∃ bank, (k,bank) ∈ history x.file r ∧
    CodeC10Values.Run x.file [] (CodeC10Recipes.entry (job r.m)) k bank
  gate : gateStart r.m ∈ path r
  legs : ∀ i ∈ CodeC10N3xGuards.sites, method i = r.m → start i ∈ path r
  values : ∀ i, location i ∈ writes x.file r →
    method i = r.m ∧ CodeC10Origin.start (card i) ∈ path r

theorem route (ok : Certified x) (r : Mask) : Route x r := by
  have mem : r ∈ masks := by
    obtain ⟨m,a,b,d⟩ := r
    cases m <;> cases a <;> cases b <;> cases d <;> decide
  have good := List.all_eq_true.mp ok.paths _ mem
  simp only [row,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,beq_iff_eq] at good
  obtain ⟨⟨⟨⟨⟨⟨_,hd⟩,chain⟩,walk⟩,gate⟩,legs⟩,values⟩ := good
  refine ⟨chain,?_,gate,?_,?_⟩
  · intro k hit
    unfold history
    cases h : path r with
    | nil => rw [h] at hit; contradiction
    | cons p ps =>
      rw [h] at hd walk hit
      have eq : p = (job r.m).root + 1 := by simpa using hd
      subst p
      exact stateAt walk (.start (fun _ _ a => a)) hit
  · intro i member same
    simpa [same] using legs i member
  · intro i hit
    have member : i ∈ CodeC10N3xBatch.sites := by cases i <;> decide
    unfold writes at hit
    simpa [hit] using values i member

variable {c : Config n} {ctx : Context n} {book : Book} {input : Input n} {p : Plan n}
  {names : Names n} {scope : String} {site : Site}

def select (c : Config n) (book : Book) (input : Input n) : Mask :=
  let skip := fun i => decide (amount c book input i = 0)
  match root input with
  | .burn => ⟨.burn,skip .outA,skip .outB,skip .outC⟩
  | .claim => ⟨.claim,skip .feeA,skip .feeB,skip .feeC⟩
  | .deposit => ⟨.deposit,skip .inA,skip .inB,skip .inC⟩

theorem selected : (select c book input).m = root input ∧
    choice (select c book input) (testPC (root input)) = true := by
  cases input <;> exact ⟨rfl,rfl⟩

theorem activeLeg (hit : active input site) :
    method site = (select c book input).m ∧
    choice (select c book input) (pc site) = decide (amount c book input site = 0) := by
  cases input <;> cases site <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem positive (prep : prepare c ctx book input = some p) (run : trading input) :
    0 < CodeC10N3xGuards.total c book input := by
  cases input <;> try contradiction
  all_goals
    rw [prepare] at prep
    split at prep <;> first | contradiction | simp_all [CodeC10N3xGuards.total]

theorem physical (ok : Certified x) (live : trading input) :
    Normal x input (choice (select c book input)) (writes x.file (select c book input)) := by
  have eq : (job (select c book input).m).root = CodeC10N3xTrace.entry input := by
    cases input <;> first | contradiction | rfl
  have go := (route ok (select c book input)).control
  rw [eq] at go
  have main : region (CodeC10N3xTrace.entry input) = true := by
    cases input <;> first | contradiction | rfl
  unfold Normal writes
  rw [eq]
  exact balanced ok.toVerified (CodeC10N3xTrace.entrypoint ok.trace input).2 main go .initial

/-- The input to each comparison comes from the same replay and every
evaluation context yields the direction taken on the certified path. -/
structure Compared (x : Loaded) (c : Config n) (book : Book) (input : Input n) (r : Mask) : Prop where
  legs : ∀ i ∈ CodeC10N3xGuards.sites, active input i → ∃ s,
    (start i,s) ∈ history x.file r ∧
    CodeC10Values.Run x.file [] (CodeC10Recipes.entry (job (method i))) (start i) s ∧
    ∀ env, evaluate x.file c book input env (job (method i)) (start i) (pc i) (leg i) s =
      some (choice r (pc i))
  gate : ∃ s, (gateStart (root input),s) ∈ history x.file r ∧
    CodeC10Values.Run x.file [] (CodeC10Recipes.entry (job (root input))) (gateStart (root input)) s ∧
    ∀ env, evaluate x.file c book input env (job (root input)) (gateStart (root input))
      (testPC (root input)) (gateArgs (root input)) s = some (choice r (testPC (root input)))

theorem Compared.decision (cmp : Compared x c book input r) :
    Decision x c book input (choice r) := by
  let e : CodeQuoteEval.Inputs := ⟨fun _ => 0,fun _ => false,fun _ => none,fun _ _ => 0⟩
  constructor
  · intro i mem hit
    obtain ⟨s,_,path,values⟩ := cmp.legs i mem hit
    exact ⟨s,e,path,values e⟩
  · intro _
    obtain ⟨s,_,path,values⟩ := cmp.gate
    exact ⟨s,e,path,values e⟩

theorem comparison (ok : Certified x) (live : trading input)
    (prep : prepare c ctx book input = some p) : Compared x c book input (select c book input) := by
  have cert := route ok (select c book input)
  constructor
  · intro i mem hit
    obtain ⟨same,branch⟩ := activeLeg (c := c) (book := book) hit
    obtain ⟨s,here,path⟩ := cert.reached _ (cert.legs i mem same)
    rw [← same] at path
    refine ⟨s,here,path,fun env => ?_⟩
    rw [branch,CodeC10N3xGuards.evaluated ok.ready ok.guards mem path c book hit env]
  · obtain ⟨same,branch⟩ := selected (c := c) (book := book) (input := input)
    obtain ⟨s,here,path⟩ := cert.reached _ cert.gate
    rw [same] at here path
    refine ⟨s,here,path,fun env => ?_⟩
    rw [branch,← decide_eq_true (positive prep live)]
    exact CodeC10N3xGuards.evaluateGate ok.ready ok.guards path c book live env

/-- For an emitted site, publication starts with the bank found in the
same history that supplied the branch operands. No bank is demanded
for an omitted service. -/
def Shared (x : Loaded) (r : Mask) (values : Site → Visit CodeSelection.Expr) :=
  ∀ i, location i ∈ writes x.file r →
    (CodeC10Origin.start (card i),(values i).state) ∈ history x.file r ∧
    (values i).job = job r.m

theorem observers (ok : Certified x) (r : Mask) (names : Names n) (c : Config n)
    (ctx : Context n) (book : Book) (input : Input n) (scope : String) :
    ∃ v : Site → Visit CodeSelection.Expr, Shared x r v ∧
      Observed x names c ctx book input scope (writes x.file r) v := by
  have cert := route ok r
  have each (i : Site) : ∃ w : Visit CodeSelection.Expr,
      location i ∈ writes x.file r →
      ((CodeC10Origin.start (card i),w.state) ∈ history x.file r ∧ w.job = job r.m) ∧
        Reached x names c ctx book input scope i w := by
    by_cases hit : location i ∈ writes x.file r
    · obtain ⟨same,mem⟩ := cert.values i hit
      obtain ⟨s,here,path⟩ := cert.reached _ mem
      obtain ⟨g,a⟩ := CodeC10N3xGuards.activation ok.ready i
      rw [← same] at path
      have walked : CodeC10Values.Run x.file
          (CodeRecipes.profile (job (method i)) CodeC10N3xBatch.present)
          (CodeC10Recipes.entry (job (method i))) (CodeC10Origin.start (card i)) s := by
        rw [(CodeC10N3xGuards.identified i).2]
        exact path
      have obs := CodeC10N3xObserver.atSite a walked names c ctx book input scope (fun _ => "")
      exact ⟨_,fun _ => ⟨⟨here,congrArg job same⟩,obs⟩⟩
    · obtain ⟨other,_⟩ := CodeC10N3xObserver.reached ok.ready names c ctx book input scope
      exact ⟨other i,fun h => (hit h).elim⟩
  obtain ⟨v,all⟩ := Classical.axiomOfChoice each
  exact ⟨v,fun i h => (all i h).1,fun i h => (all i h).2⟩

theorem together (ok : Certified x) (live : trading input) (prep : prepare c ctx book input = some p)
    (names : Names n) (scope : String) :
    let r := select c book input
    let log := writes x.file r
    Compared x c book input r ∧ Normal x input (choice r) log ∧
      log = CodeC10N3xTrace.visits c ctx book input ∧ log.Nodup ∧
      ∃ v : Site → Visit CodeSelection.Expr, Shared x r v ∧
        Observed x names c ctx book input scope log v ∧
        log.map (readback x v) = p.ops.map (expectedPair names scope) := by
  intro r log
  have cmp := comparison ok live prep
  have run := physical (c := c) (book := book) ok live
  obtain ⟨v,common,obs⟩ := observers ok r names c ctx book input scope
  have seq := CodeC10N3xExecution.sequence ok.toVerified cmp.decision run ctx
  have pubs := CodeC10N3xExecution.delivered ok.toVerified cmp.decision prep run obs
  refine ⟨cmp,run,seq.2,?_,v,common,obs,pubs.2⟩
  obtain ⟨_,path,_⟩ := run
  exact CodeC10N3xExecution.once ok.toVerified cmp.decision path ctx

end SoraSwap.CodeC10N3xCaller
