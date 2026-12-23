/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Authority
import SoraSwap.CodeQuoteDelivery

/-!
N3x private amount tables in C10. Check the whole straight caller prefix,
including the earlier authorization call, at every history reaching an
amount selection. The ABI shapes and economic model are shared with the
source quote proofs. All instruction addresses and decoders here are C10.
-/
namespace SoraSwap.CodeC10N3xAmounts
open CodeC10Policy (Loaded)
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Values (initial step Run)
open CodeC10Recipes (jobs goals entry)
open CodeC10Track (inspect)
open CodeC10Origin (start)
open CodeFacts (Word Loc Bank Extends)
open CodeQuoteCalls (Order Slot Log)
open CodeCatalog (Card)
open CodeRecipes (Job hub)
open CodeQuoteBinding (dep frame ticket)
open CodeQuotePlan (Request)
open CodeQuoteDelivery (operation amount extra)
open N3xExecution.Projection

def job : Order → Job
  | .burn => jobs[3]
  | .mint => jobs[5]

def method : Order → CodeC10Authority.Method
  | .burn => CodeC10Authority.redeem
  | .mint => CodeC10Authority.deposit

def callPC : Order → Nat
  | .burn => 264
  | .mint => 889

def target : Order → Nat
  | .burn => 2651
  | .mint => 1964

def copied : Order → Nat
  | .burn => 271
  | .mint => 898

def card : Slot → Card
  | .usdt => CodeC10Catalog.book[20]
  | .usdc => CodeC10Catalog.book[21]
  | .kusd => CodeC10Catalog.book[22]
  | .minted => CodeC10Catalog.book[29]

def result (o : Order) (k : Nat) := Word.result (target o) o.size k o.args

def goal (s : Slot) : CodeRecipes.Goal :=
  ⟨start (card s),[("user",.reg (method s.order).reg,.authority),
    (s.label,s.location,result s.order s.index)]⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem layout (s : Slot) :
    card s ∈ CodeC10Authority.sites (method s.order) ∧
    job s.order ∈ jobs ∧ (job s.order).owner = hub ∧
    goal s ∈ goals (job s.order) [] ∧ copied s.order < start (card s) ∧
    s.index < s.order.size ∧
    CodeC10Resolved.decode (job s.order) (result s.order s.index) = some (dep s) ∧
    CodeC10Resolved.dependencies (job s.order) (goal s) (card s) = some (frame s) := by
  have member : goal s ∈ goals (job s.order) [] := by
    cases s
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_,?_,?_,member,?_⟩ <;> cases s <;> decide +kernel

theorem sizes (o : Order) :
    (job o).root = (method o).entry ∧ (job o).params = o.job.params ∧
    o.count = (job o).params.length ∧ o.input % 8 = 0 ∧
    o.input + 8*o.count = o.output ∧ o.output + 8*o.size ≤ (job o).bytes ∧
    entry (job o) ≤ callPC o ∧ callPC o + 1 < copied o := by
  cases o <;> decide +kernel

/-- Record the same transitions as Run with the bank before each step. -/
inductive History (f : File) (first : Nat) : Nat → Bank → Log → Prop
  | begin {a} : Extends initial a → History f first first a []
  | more {i j a b log} : History f first i a log → j ∈ CodeC10Values.next f i a →
      Extends (step f [] i a) b → History f first j b (log ++ [(i,a)])

variable {f : File} {first i len : Nat} {u : Bank} {log : Log} {o : Order}

theorem traced (path : Run f [] first i u) : ∃ prior, History f first i u prior := by
  induction path with
  | start ok => exact ⟨[],.begin ok⟩
  | more _ edge change ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.more h edge change⟩

theorem History.run (h : History f first i u log) : Run f [] first i u := by
  induction h with
  | begin ok => exact .start ok
  | more _ edge change ih => exact .more ih edge change

theorem History.order (h : History f first i u log) :
    CodeC10Ranks.Path (text f) first i (log.map Prod.fst).reverse := by
  induction h with
  | begin => exact .here
  | more _ edge _ ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,
      List.reverse_singleton,List.singleton_append]
    exact .more ih (CodeC10Ranks.edge edge)

def straight (f : File) (first len : Nat) :=
  (List.range len).all fun k =>
    decide (CodeRanks.successors (first+k) (instruction (text f) (first+k)) = [first+k+1])

def replay (f : File) (first : Nat) (seed : Bank) : Nat → Bank
  | 0 => seed
  | k+1 => step f [] (first+k) (replay f first seed k)

def Visit (f : File) (first : Nat) (log : Log) (k : Nat) :=
  ∃ a, log[k]? = some (first+k,a) ∧ Extends (replay f first initial k) a

theorem prefixHistory (line : straight f first len = true)
    (path : History f first i u log) :
    (∀ k < len, k < log.length → Visit f first log k) ∧
    (log.length < len → i = first + log.length ∧ Extends (replay f first initial log.length) u) := by
  induction path with
  | begin ext => exact ⟨by simp,fun _ => ⟨rfl,ext⟩⟩
  | @more pc j a b xs _ edge change ih =>
    constructor
    · intro k bound here
      by_cases earlier : k < xs.length
      · obtain ⟨state,seen,known⟩ := ih.1 k bound earlier
        exact ⟨_,by rw [List.getElem?_append_left earlier,seen],known⟩
      · simp only [List.length_append,List.length_cons,List.length_nil] at here
        have eq : k = xs.length := by omega
        subst k
        obtain ⟨rfl,known⟩ := ih.2 bound
        exact ⟨a,by simp,known⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      intro short
      have bound : xs.length < len := by omega
      obtain ⟨rfl,known⟩ := ih.2 bound
      have atPC := of_decide_eq_true (List.all_eq_true.mp line xs.length (List.mem_range.mpr bound))
      have dest := CodeC10Ranks.edge edge
      rw [atPC,List.mem_singleton] at dest
      exact ⟨dest,(CodeC10Values.advance known).trans change⟩

def before (o : Order) := callPC o - entry (job o)
def finish (o : Order) := copied o - entry (job o)
def output (o : Order) (k : Nat) := Loc.stack (o.output + 8*k)

def checkCaller (f : File) (o : Order) :=
  let first := entry (job o)
  let state := replay f first initial
  straight f first (finish o + 1) &&
    decide (instruction (text f) (callPC o) = .call (target o)) &&
    CodeQuoteCalls.setup o (state (before o)) &&
    (List.range o.size).all fun k =>
      decide (state (before o+1) (output o k) = some (result o k) ∧
        state (finish o) (o.destination k) = some (result o k))

structure Issued (f : File) (o : Order) (log : Log) : Prop where
  call : instruction (text f) (callPC o) = .call (target o)
  visits : ∀ k ≤ finish o, Visit f (entry (job o)) log k
  tables : ∃ a b c,
    log[before o]? = some (callPC o,a) ∧ CodeQuoteCalls.Prepared o a ∧
    log[before o+1]? = some (callPC o+1,b) ∧
    log[finish o]? = some (copied o,c) ∧
    ∀ k < o.size, b (output o k) = some (result o k) ∧
      c (o.destination k) = some (result o k)

theorem issued (ok : checkCaller f o = true)
    (path : History f (entry (job o)) i u log) (later : copied o < i) : Issued f o log := by
  simp only [checkCaller,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at ok
  obtain ⟨⟨⟨line,call⟩,args⟩,values⟩ := ok
  obtain ⟨atPC,order⟩ := (sizes o).2.2.2.2.2.2
  have beginPC : entry (job o) + before o = callPC o := Nat.add_sub_of_le atPC
  have endPC : entry (job o) + finish o = copied o := Nat.add_sub_of_le (by omega)
  obtain ⟨seen,short⟩ := prefixHistory line path
  have visits (k) (bound : k ≤ finish o) : Visit f (entry (job o)) log k := by
    refine seen k (by omega) (Nat.lt_of_not_ge fun h => ?_)
    have impossible := (short (by omega)).1
    omega
  obtain ⟨a,first,ea⟩ := visits (before o) (by omega)
  obtain ⟨b,returned,eb⟩ := visits (before o+1) (by omega)
  obtain ⟨c,last,ec⟩ := visits (finish o) (by omega)
  rw [beginPC] at first
  rw [← Nat.add_assoc,beginPC] at returned
  rw [endPC] at last
  exact ⟨call,visits,a,b,c,first,CodeQuoteCalls.prepared args ea,returned,last,
    fun k h => ⟨eb _ _ (values k h).1,ec _ _ (values k h).2⟩⟩

/-! The private program has two checked windows. The first loads the
parameters and saves the output pointer. The second starts at the load
of the saved output pointer. Fresh tags name the independent local words
at that point, before any result has been written to the output table. -/

def inputsReady : Order → Nat
  | .burn => 2666
  | .mint => 1981

def writesBegin : Order → Nat
  | .burn => 2849
  | .mint => 2303

def retPC : Order → Nat
  | .burn => 2870
  | .mint => 2325

def inputReg : Nat → Loc
  | 0 => .reg 24
  | 1 => .reg 23
  | _ => .reg 9

def localResult : Order → Nat → Loc
  | .burn, 0 => .reg 7
  | .burn, 1 => .reg 5
  | .burn, 2 => .reg 22
  | .burn, 3 => .reg 6
  | .burn, 4 => .reg 4
  | .burn, _ => .reg 20
  | .mint, 0 => .reg 18
  | .mint, k => .stack (16 + 8*k)

def tag (k : Nat) := Word.pair .output (.num k)

def locals (o : Order) := CodeFacts.bank ([(Loc.reg 31,Word.frame 0),(.stack 16,.output)] ++
  (List.range o.size).map fun k => (localResult o k,tag k))

def leading (o : Order) := inputsReady o - (target o + 1)
def trailing (o : Order) := retPC o - writesBegin o

/-- Each instruction in the window has ordinary fallthrough. Unknown
words may be refined after each step, as in the caller activation. -/
def ordinary (f : File) (pc len : Nat) :=
  (List.range len).all fun k => decide (instruction (text f) (pc+k) = .next)

inductive Window (f : File) (pc : Nat) (seed : Bank) : Nat → Bank → Prop
  | start {a} : Extends seed a → Window f pc seed 0 a
  | step {k a b} : Window f pc seed k a → instruction (text f) (pc+k) = .next →
      Extends (CodeC10Values.step f [] (pc+k) a) b → Window f pc seed (k+1) b

theorem Window.known {seed : Bank} (path : Window f first seed len u) :
    Extends (replay f first seed len) u := by
  induction path with
  | start ok => exact ok
  | step _ _ change ih => exact (CodeC10Values.advance ih).trans change

theorem replayed {seed : Bank} (h : ordinary f first len = true) :
    Window f first seed len (replay f first seed len) := by
  simp only [ordinary,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  induction len with
  | zero => exact .start (fun _ _ seen => seen)
  | succ k ih =>
    exact .step (ih fun j lt => h j (by omega)) (h k (by omega)) (fun _ _ seen => seen)

def Enter (f : File) (o : Order) := Window f (target o+1) initial (leading o)
def Exit (f : File) (o : Order) := Window f (writesBegin o) (locals o) (trailing o)

def last (o : Order) := (CodeC10Authority.frame (method o).reg (target o)).last
def frameSize (o : Order) := (CodeC10Authority.frame (method o).reg (target o)).size

def depth (o : Order) (pc : Nat) :=
  if pc ≤ retPC o then pc - writesBegin o else 0

/-- A local call can resume only at the following instruction. Require
ordinary predecessors throughout the return window, including the RET. -/
def closed (f : File) (o : Order) :=
  (CodeC10Authority.pcs (target o) (last o)).all fun pc =>
    (decide (instruction (text f) pc = .ret) == (pc == retPC o)) &&
    (CodeRanks.successors pc (instruction (text f) pc)).all fun j =>
      CodeC10Authority.region (target o) (last o) j &&
      decide (depth o j = 0 ∨ (j = pc+1 ∧ depth o j = depth o pc + 1))

def Endpoints (f : File) (o : Order) :=
  ∀ pc prior, CodeC10Ranks.Path (text f) (target o) pc prior → instruction (text f) pc = .ret →
    pc = retPC o ∧ ∃ earlier, prior = CodePassage.previous (retPC o) (trailing o) ++ earlier

theorem endpoints (checked : closed f o = true) : Endpoints f o := by
  intro pc prior path done
  have walk : CodeC10Authority.region (target o) (last o) pc = true ∧
      ∃ earlier, prior = CodePassage.previous pc (depth o pc) ++ earlier := by
    clear done
    induction path with
    | here => exact ⟨by cases o <;> decide,[],by cases o <;> rfl⟩
    | @more i j prev _ edge ih =>
      obtain ⟨live,earlier,trace⟩ := ih
      have row := List.all_eq_true.mp checked i (CodeC10Authority.listed live)
      rw [Bool.and_eq_true] at row
      have move := List.all_eq_true.mp row.2 j edge
      rw [Bool.and_eq_true,decide_eq_true_eq] at move
      refine ⟨move.1,?_⟩
      rcases move.2 with zero | ⟨eq,inc⟩
      · exact ⟨i :: prev,by rw [zero]; rfl⟩
      · exact ⟨earlier,by rw [inc,eq,CodePassage.previous,Nat.add_sub_cancel,trace]; rfl⟩
  have row := List.all_eq_true.mp checked pc (CodeC10Authority.listed walk.1)
  rw [Bool.and_eq_true] at row
  have stop : pc = retPC o := by simpa [done] using row.1
  refine ⟨stop,?_⟩
  rw [stop,depth,ite_eq_left (Nat.le_refl _)] at walk
  exact walk.2

def checkHelper (f : File) (o : Order) :=
  let front := replay f (target o+1) initial (leading o)
  let back := replay f (writesBegin o) (locals o) (trailing o)
  closed f o && decide (CodeC10Word.decode (CodeFlow.fetch (text f) (target o)) =
    some (.immediate 0x20 31 31 (-(frameSize o : Int))) ∧
    CodeC10Word.decode (CodeFlow.fetch (text f) (retPC o-1)) =
    some (.immediate 0x20 31 31 (frameSize o))) &&
    ordinary f (target o+1) (leading o) && ordinary f (writesBegin o) (trailing o) &&
    decide (instruction (text f) (retPC o) = .ret ∧
      front (.stack 16) = some .output ∧ back (.reg 10) = some .output ∧
      back (.reg 11) = some (.num o.size)) &&
    ((List.range o.count).all fun k => decide (front (inputReg k) = some (.param k))) &&
    (List.range o.size).all fun k =>
      decide (back (.out (8*k)) = some (tag k))

structure Helper (f : File) (o : Order) : Prop where
  control : Endpoints f o
  stack : CodeC10Word.decode (CodeFlow.fetch (text f) (target o)) =
    some (.immediate 0x20 31 31 (-(frameSize o : Int))) ∧
    CodeC10Word.decode (CodeFlow.fetch (text f) (retPC o-1)) =
    some (.immediate 0x20 31 31 (frameSize o))
  front : target o + 1 + leading o = inputsReady o ∧ ∃ a, Enter f o a
  back : writesBegin o + trailing o = retPC o ∧ ∃ a, Exit f o a
  ret : instruction (text f) (retPC o) = .ret
  args : ∀ a, Enter f o a → a (.stack 16) = some .output ∧
    ∀ k < o.count, a (inputReg k) = some (.param k)
  results : ∀ a, Exit f o a → a (.reg 10) = some .output ∧ a (.reg 11) = some (.num o.size) ∧
    ∀ k < o.size, locals o (localResult o k) = some (tag k) ∧ a (.out (8*k)) = some (tag k)

theorem helper (ok : checkHelper f o = true) : Helper f o := by
  simp only [checkHelper,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨control,stack⟩,front⟩,back⟩,ret,ptr,table,width⟩,args⟩,out⟩ := ok
  have distinct : (List.range o.size).all (fun k =>
      decide (locals o (localResult o k) = some (tag k))) = true := by
    cases o <;> decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at distinct
  exact ⟨endpoints control,stack,⟨by cases o <;> rfl,_,replayed front⟩,
    ⟨by cases o <;> rfl,_,replayed back⟩,ret,
    fun _ p => ⟨Window.known p _ _ ptr,fun k lt => Window.known p _ _ (args k lt)⟩,
    fun _ p => ⟨Window.known p _ _ table,Window.known p _ _ width,
      fun k lt => ⟨distinct k lt,Window.known p _ _ (out k lt)⟩⟩⟩

def check (x : Loaded) :=
  x.file.owner != hub || [Order.burn,.mint].all fun q =>
    checkCaller x.file q && checkHelper x.file q

variable {files : List Loaded} {x : Loaded} {s : Slot}

def Selection (x : Loaded) (s : Slot) :=
  History x.file (entry (job s.order)) (start (card s))

structure Verified (x : Loaded) (s : Slot) : Prop where
  selected : CodeC10Origin.Selected x.file (card s)
  packet : CodeC10Publish.Verified x.file (card s).pc (CodePolicy.number (card s).op)
  header : CodeC10Track.header x (job s.order) = true
  child : Helper x.file s.order
  reachable : ∃ a prior, Selection x s a prior
  path : ∀ a prior, Selection x s a prior → Issued x.file s.order prior ∧
    (start (card s) :: (prior.map Prod.fst).reverse).Nodup ∧
    (inspect s.location).run a = some (result s.order s.index)
  user : ∀ {α : Type} {actor arg tmp : α}, CodeC10Authority.Run (text x.file)
    (method s.order) actor (start (card s)) arg tmp → arg = actor

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = hub → ∀ s, Verified x s

theorem verified (activation : CodeC10Activation.Verified files)
    (authority : CodeC10Authority.All files) (checked : files.all check = true) : All files := by
  intro x mem owner s
  have planned : method s.order ∈ [CodeC10Authority.redeem,CodeC10Authority.deposit] := by
    cases s <;> simp [Slot.order,method]
  obtain ⟨site,listed,name,goalMem,later,_⟩ := layout s
  obtain ⟨_,_,_,user⟩ := (authority x mem owner _ planned).2.2 _ site
  obtain ⟨_,entryOK⟩ := CodeC10Entry.find activation.selection.checked mem
  have id : (card s).owner = x.file.owner := by rw [owner]; cases s <;> rfl
  obtain ⟨selected,packet,_⟩ := entryOK.operands _ (CodeC10Entry.member.mpr
    ⟨(List.mem_filter.mp site).1,id⟩)
  have same := name.trans owner.symm
  obtain ⟨head,checkedWords⟩ :=
    CodeC10Track.instanceOf activation.facts mem listed same (fun _ => true)
  have prof : CodeRecipes.profile (job s.order) (fun _ => true) = [] := by cases s <;> rfl
  rw [prof] at checkedWords
  obtain ⟨_,ranks⟩ := CodeC10Ranks.instanceOf activation.ranks mem listed same
  have reach := CodeC10Walk.atImage activation.reachable mem _
    (List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr same⟩) []
    (by cases s <;> exact List.mem_cons_self) (start (card s))
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,goalMem,rfl⟩)))
  obtain ⟨a,run⟩ := reach
  have both := List.all_eq_true.mp checked _ mem
  simp only [check,owner,bne_self_eq_false,Bool.false_or,List.all_eq_true,Bool.and_eq_true] at both
  obtain ⟨caller,callee⟩ := both s.order (by cases s <;> simp [Slot.order])
  refine ⟨selected,packet,head,helper callee,⟨a,traced run⟩,?_,user⟩
  intro state prior path
  exact ⟨issued caller path later,(ranks.path ranks.entry (History.order path)).2.2.2,
    (checkedWords.words _ goalMem state (History.run path)).2 _
      (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem covered (ok : All files) (writes : CodeC10Entry.Verified files) :
    ∃ x ∈ files, x.file.owner = hub ∧ ∀ s, Verified x s := by
  obtain ⟨x,mem,name⟩ := writes.total _ (List.mem_filter.mp (layout .minted).1).1
  have owner : x.file.owner = hub := name.symm
  exact ⟨x,mem,owner,ok _ mem owner⟩

/-! Interpret the arguments and pre-epilogue local quantities in the
source model. The arithmetic between the two private windows is a premise.
The caller's result table, copy positions and published amounts follow. -/
open CodePublicFrame (Names render)
open CodeSelection (Algebra eval)
open CodeOrigin (term)

def supplied (r : Request) (o : Order) (a : Bank) (loc : Nat → Loc) :=
  ((List.range o.count).map fun k => do
    let some (.param i) := a (loc k) | none
    r.args[i]?).mapM id

variable {r : Request} {n : Nat} {c : Config n} {ctx : Context n} {book : Book} {p : Plan n}

theorem arguments (matching : r.order = o) (loc : Nat → Loc)
    (read : ∀ k < o.count, u (loc k) = some (.param k)) :
    supplied r o u loc = some r.args := by
  unfold supplied
  have exactArgs : ((List.range o.count).map fun k => do
      let some (.param i) := u (loc k) | none
      r.args[i]?) = (List.range o.count).map (fun k => r.args[k]?) := by
    apply List.map_congr_left
    intro k present
    rw [read k (List.mem_range.mp present)]
  rw [exactArgs,← matching]
  cases r <;> rfl

def response (c : Config n) (ctx : Context n) (book : Book) : Nat → List Nat → Option (List Nat)
  | 1964, [a,b,d] => (quoteMint c ctx book a b d).map (CodeQuoteViews.deposit c a b d)
  | 2651, [q] => (quoteAssets c ctx book q).map (CodeQuoteViews.burn c book q)
  | _, _ => none

theorem accepted (ok : prepare c ctx book r.input = some p) :
    response c ctx book (target r.order) r.args = some (ticket c book r) ∧
    CodeQuotePlan.consume c book ctx.actor r (ticket c book r) = some p := by
  cases r with
  | deposit a b d =>
    simp only [Request.input,prepare] at ok
    split at ok
    · rename_i allowed
      obtain ⟨_,_,quote,pos⟩ := allowed
      refine ⟨?_,?_⟩
      · simp only [Request.order,Request.args,target,response,quote,Option.map_some,ticket]
      · change (if 0 < minted c a b d then some (depositPlan c book ctx.actor a b d)
                else none) = some p
        rw [ite_eq_left pos]
        exact ok
    · contradiction
  | burn q =>
    simp only [Request.input,prepare] at ok
    split at ok
    · rename_i allowed
      obtain ⟨_,_,quote,pos⟩ := allowed
      have hit : quoteAssets c ctx book q = some (amounts c book q) := by
        unfold quoteRedeem quoteAssets at quote
        unfold quoteAssets
        split <;> simp_all
      refine ⟨?_,?_⟩
      · simp only [Request.order,Request.args,target,response,hit,Option.map_some,ticket]
      · rw [ticket,CodeQuotePlan.payout,ite_eq_left pos]
        exact ok
    · contradiction

def localValues (o : Order) (meaning : Word → Option Nat) :=
  (List.range o.size).map fun k => (locals o (localResult o k)).bind meaning

/-- Only the source semantics of the locals *before* the output stores.
The request is read through the actual input registers of the child. -/
def Computes (c : Config n) (ctx : Context n) (book : Book) (o : Order) (r : Request)
    (child : Bank) (meaning : Word → Option Nat) :=
  ∀ args out, supplied r o child inputReg = some args →
    response c ctx book (target o) args = some out →
    localValues o meaning = out.map some

variable {child ret : Bank} {inner outer : Word → Option Nat}

/-- Equal offsets refer to the same payload across the actual private
return. This ABI relation does not specify which values occupy the slots. -/
def Handoff (o : Order) (r : Request) (log : Log) (child ret : Bank)
    (outer inner : Word → Option Nat) :=
  ∀ a b, log[before o]? = some (callPC o,a) → log[before o+1]? = some (callPC o+1,b) →
    CodeQuoteCalls.Prepared o a →
    supplied r o a (fun k => .stack (o.input+8*k)) = supplied r o child inputReg →
    ret (.reg 10) = some .output → ret (.reg 11) = some (.num o.size) →
    ∀ k < o.size, ∀ w z, b (output o k) = some w → ret (.out (8*k)) = some z →
      outer w = inner z

theorem slots (ok : Verified x s) (path : Selection x s u log)
    (input : Enter x.file s.order child) (exit : Exit x.file s.order ret)
    (order : r.order = s.order) (success : prepare c ctx book r.input = some p)
    (body : Computes c ctx book s.order r child inner)
    (link : Handoff s.order r log child ret outer inner) :
    ∀ k < s.order.size, outer (result s.order k) = (ticket c book r)[k]? := by
  obtain ⟨a,b,_,first,setup,after,_,words⟩ := (ok.path _ _ path).1.tables
  have args := arguments order inputReg (ok.child.args _ input).2
  have same := (arguments order _ setup.words).trans args.symm
  obtain ⟨table,size,written⟩ := ok.child.results _ exit
  have typed := body _ _ args (by rw [← order]; exact (accepted success).1)
  intro k lt
  obtain ⟨source,dest⟩ := written k lt
  rw [link a b first after setup same table size k lt _ _ (words k lt).1 dest]
  have width := (CodeQuoteBinding.width c book r).2.trans (congrArg Order.size order)
  have value := congrArg (fun vs => vs[k]?) typed
  simp only [localValues,List.getElem?_map,List.getElem?_range,lt,
    Option.map_some,source,Option.bind_some] at value
  rw [List.getElem?_eq_getElem (by omega),Option.map_some,Option.some.injEq] at value
  exact value.trans (List.getElem?_eq_getElem (by omega)).symm

def scalar (names : Names n) (c : Config n) : String → Option String
  | "VaultAccount" => some (names.account c.hub.vault)
  | "N3xAsset" => some (names.asset c.hub.token)
  | "UsdtAsset" => some (names.asset c.hub.a)
  | "UsdcAsset" => some (names.asset c.hub.b)
  | "KusdAsset" => some (names.asset c.hub.c)
  | _ => none

def assetIndex : Slot → Nat
  | .minted => 17
  | .usdt => 19
  | .usdc => 20
  | .kusd => 21

variable {α : Type} {alg : Algebra α} {view : α → String}
  {pub : CodePublish.Primitives α} {names : Names n} {scope : String} {tmp : α}

structure Reads (x : Loaded) (u : Bank) (outer : Word → Option Nat)
    (alg : Algebra α) (view : α → String) (names : Names n) (c : Config n)
    (who : Fin n) (scope : String) : Prop where
  actor : view alg.authority = names.account who
  scopeValue : view alg.zero = scope
  state : ∀ field k schema value, CodeC10Origin.Scalar x.file field k schema →
    scalar names c field = some value → view (eval alg (term (.state k schema))) = value
  quantity : ∀ loc w q, (inspect loc).run u = some w → outer w = some q →
    view (eval alg (term loc)) = AssetNumber.magnitude q

def ordered (s : Slot) (who vault token q scope : String) :=
  match s with
  | .minted => [who,token,q]
  | _ => [vault,who,token,q,scope]

theorem rendered (ok : Verified x s)
    (user : CodeC10Authority.Run (text x.file) (method s.order) alg.authority (start (card s))
      (alg.reg (method s.order).reg) tmp)
    (reads : Reads x u outer alg view names c ctx.actor scope)
    (out : List Nat)
    (amountRead : view (eval alg (term s.location)) = AssetNumber.magnitude (amount s out)) :
    ((card s).op,some ((CodeDelivery.values (card s) alg).map view)) =
      render names (operation c ctx.actor s out) (extra scope s) := by
  have authority := (congrArg view (ok.user user)).trans reads.actor
  have asset := ok.selected.names
    (CodeQuoteBinding.token s,.state (assetIndex s) 18) (by cases s <;> decide +kernel)
  have token := reads.state (CodeQuoteBinding.token s) (assetIndex s) 18
    (names.asset (operation c ctx.actor s out).asset) (CodeC10Origin.state asset rfl)
    (by cases s <;> rfl)
  have order : (CodeDelivery.values (card s) alg).map view =
      ordered s (view (alg.reg (method s.order).reg))
        (view (eval alg (term (.state 9 10)))) (view (eval alg (term (.state (assetIndex s) 18))))
        (view (eval alg (term s.location))) (view alg.zero) := by cases s <;> rfl
  rw [order,authority,token,amountRead,reads.scopeValue]
  by_cases mint : s = .minted
  · subst s
    rfl
  have held := ok.selected.names ("VaultAccount",.state 9 10)
    (by cases s <;> first | contradiction | decide +kernel)
  rw [reads.state _ _ _ (names.account c.hub.vault) (CodeC10Origin.state held rfl) rfl]
  cases s <;> first | contradiction | rfl

/-- An accepted source operation and a positive payout are required
for membership in the ledger plan. In particular a zero redemption leg
is omitted by the source. Reachability of a symbolic selection alone
does not imply that the source operation executes. -/
theorem delivered (ok : Verified x s) (path : Selection x s u log)
    (input : Enter x.file s.order child) (exit : Exit x.file s.order ret)
    (order : r.order = s.order) (success : prepare c ctx book r.input = some p)
    (body : Computes c ctx book s.order r child inner)
    (link : Handoff s.order r log child ret outer inner)
    (user : CodeC10Authority.Run (text x.file) (method s.order) alg.authority (start (card s))
      (alg.reg (method s.order).reg) tmp)
    (reads : Reads x u outer alg view names c ctx.actor scope)
    (keep : CodeDelivery.Preserves (card s) alg pub view)
    (live : 0 < amount s (ticket c book r)) :
    (ticket c book r)[s.index]? = some (amount s (ticket c book r)) ∧
    operation c ctx.actor s (ticket c book r) ∈ p.ops ∧
    ∃ packet, CodeC10Visible.observe x.file (card s) alg pub view = some (packet,packet) ∧
      ((card s).op,some packet) =
        render names (operation c ctx.actor s (ticket c book r)) (extra scope s) := by
  have bound := (layout s).2.2.2.2.2.1
  have hit : (ticket c book r)[s.index]? = some (amount s (ticket c book r)) := by
    have width := (CodeQuoteBinding.width c book r).2.trans (congrArg Order.size order)
    simp [amount,show s.index < (ticket c book r).length by omega]
  have slot := slots ok path input exit order success body link _ bound
  have quantity := reads.quantity _ _ _ (ok.path _ _ path).2.2 (slot.trans hit)
  refine ⟨hit,CodeQuoteDelivery.batch (accepted success).2 order live,_,
    ?_,rendered ok user reads _ quantity⟩
  obtain ⟨regs,t,setup,_,ran,logEq,del⟩ :=
    CodeC10Origin.delivered ok.selected ok.packet alg pub
  have direct : CodeC10Publish.original (CodePolicy.number (card s).op) pub regs =
      CodePublish.inputs (CodePolicy.number (card s).op) regs := by cases s <;> rfl
  have eq := del.preserves String view (by rw [logEq]; exact keep)
  rw [direct,← del.order,logEq] at eq
  simp only [CodeC10Visible.observe,setup,ran,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,logEq,eq,CodeDelivery.values]

end SoraSwap.CodeC10N3xAmounts
