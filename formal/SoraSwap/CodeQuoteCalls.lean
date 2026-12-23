/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRanks
import SoraSwap.CodeWalk

/-!
Follow every caller history from entry through the N3x quote call,
its return table and all ten result copies. The private call is one
returning step in CodeValues. Results remain symbolic until related
to a callee execution. The caller's other unknown words may vary.
-/
namespace SoraSwap.CodeQuoteCalls
open CodeFacts (Loc Word Bank Extends)
open CodeFlow (instruction)
open CodeImage (File text)
open CodeValues (Run step initial)
open CodeRecipes (Job jobs goals hub)
open CodePolicy (Loaded)

abbrev Log := List (Nat × Bank)

/-- The same activation steps as Run, retaining the state immediately
    before each instruction in chronological order. -/
inductive Trace (f : File) (start : Nat) : Nat → Bank → Log → Prop
  | start {s} : Extends initial s → Trace f start start s []
  | more {i j s u prior} : Trace f start i s prior → j ∈ CodeValues.next f i s →
      Extends (step f [] i s) u → Trace f start j u (prior ++ [(i,s)])

variable {f : File} {start i len : Nat} {s : Bank} {prior : Log}

theorem traced (run : Run f [] start i s) : ∃ prior, Trace f start i s prior := by
  induction run with
  | start ext => exact ⟨[],.start ext⟩
  | more _ edge change ih =>
    obtain ⟨_,prefixTrace⟩ := ih
    exact ⟨_,.more prefixTrace edge change⟩

theorem Trace.run (path : Trace f start i s prior) : Run f [] start i s := by
  induction path with
  | start ext => exact .start ext
  | more _ edge change ih => exact .more ih edge change

theorem Trace.order (path : Trace f start i s prior) :
    CodeRanks.Path (text f) start i (prior.map Prod.fst).reverse := by
  induction path with
  | start => exact .here
  | more _ edge _ ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
    exact .more ih (CodeRanks.edge edge)

def straight (f : File) (start len : Nat) :=
  (List.range len).all fun k =>
    decide (CodeRanks.successors (start+k) (instruction (text f) (start+k)) = [start+k+1])

def replay (f : File) (start : Nat) : Nat → Bank
  | 0 => initial
  | k+1 => step f [] (start+k) (replay f start k)

def At (f : File) (start : Nat) (prior : Log) (k : Nat) :=
  ∃ a, prior[k]? = some (start+k,a) ∧ Extends (replay f start k) a

theorem tracked (line : straight f start len = true) (path : Trace f start i s prior) :
    (∀ k < len, k < prior.length → At f start prior k) ∧
    (prior.length < len → i = start + prior.length ∧ Extends (replay f start prior.length) s) := by
  induction path with
  | start ext => exact ⟨by simp,fun _ => ⟨rfl,ext⟩⟩
  | @more pc j a u xs _ edge change ih =>
    constructor
    · intro k inside present
      by_cases earlier : k < xs.length
      · obtain ⟨state,atK,known⟩ := ih.1 k inside earlier
        exact ⟨state,by rw [List.getElem?_append_left earlier,atK],known⟩
      · simp only [List.length_append,List.length_cons,List.length_nil] at present
        have eq : k = xs.length := by omega
        subst k
        obtain ⟨rfl,known⟩ := ih.2 inside
        exact ⟨a,by simp,known⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]
      intro smaller
      have bound : xs.length < len := by omega
      obtain ⟨rfl,known⟩ := ih.2 bound
      have atPC := of_decide_eq_true (List.all_eq_true.mp line xs.length (List.mem_range.mpr bound))
      have successor := CodeRanks.edge edge
      rw [atPC,List.mem_singleton] at successor
      exact ⟨successor,(CodeValues.advance known).trans change⟩

theorem through (line : straight f start len = true) (path : Trace f start i s prior)
    (later : start + len ≤ i) : ∀ k < len, At f start prior k := by
  obtain ⟨known,last⟩ := tracked line path
  intro k less
  apply known k less
  apply Nat.lt_of_not_ge
  intro h
  have eq := (last (by omega)).1
  omega

inductive Order where
  | burn
  | mint

def Order.job : Order → Job
  | .burn => jobs[3]
  | .mint => jobs[5]

def Order.entry (o : Order) := o.job.entry

def Order.pc : Order → Nat
  | .burn => 222
  | .mint => 852

def Order.target : Order → Nat
  | .burn => 2821
  | .mint => 2038

def Order.input : Order → Nat
  | .burn => 128
  | .mint => 160

def Order.output : Order → Nat
  | .burn => 136
  | .mint => 184

def Order.count (o : Order) := o.job.params.length

def Order.size : Order → Nat
  | .burn => 6
  | .mint => 4

def Order.args : Order → Word
  | .burn => .pair (.param 0) (.num 0)
  | .mint => .pair (.param 0) (.pair (.param 1) (.pair (.param 2) (.num 0)))

def Order.copied : Order → Nat
  | .burn => 231
  | .mint => 863

def Order.destination (o : Order) (slot : Nat) : Loc :=
  match o with
  | .burn => .reg (9-slot)
  | .mint => .stack (24+8*slot)

def Order.result (o : Order) (slot : Nat) := Word.result o.target o.size slot o.args

def Order.before (o : Order) := o.pc - o.entry
def Order.finish (o : Order) := o.copied - o.entry

def setup (o : Order) (s : Bank) :=
  decide (s (.reg 10) = some (.frame o.input)) &&
  decide (s (.reg 11) = some (.num o.count)) &&
  decide (s (.reg 12) = some (.frame o.output)) &&
  decide (s (.reg 13) = some (.num o.size)) &&
  decide (CodeFacts.args.run s = some o.args) &&
  (List.range o.count).all fun k => decide (s (.stack (o.input+8*k)) = some (.param k))

def output (o : Order) (s : Bank) :=
  (List.range o.size).all fun k => decide (s (.stack (o.output+8*k)) = some (o.result k))

def copied (o : Order) (s : Bank) :=
  (List.range o.size).all fun k => decide (s (o.destination k) = some (o.result k))

def check (f : File) (o : Order) :=
  straight f o.entry (o.finish+1) && decide (instruction (text f) o.pc = .call o.target) &&
    setup o (replay f o.entry o.before) &&
    output o (replay f o.entry (o.before+1)) &&
    copied o (replay f o.entry o.finish)

/-- The selected input table and the four ABI registers immediately
    before the call. For each caller the result table starts exactly
    after the last input word, and fits entirely inside the frame. -/
structure Prepared (o : Order) (a : Bank) : Prop where
  input : a (.reg 10) = some (.frame o.input)
  count : a (.reg 11) = some (.num o.count)
  output : a (.reg 12) = some (.frame o.output)
  size : a (.reg 13) = some (.num o.size)
  arguments : CodeFacts.args.run a = some o.args
  words : ∀ k < o.count, a (.stack (o.input+8*k)) = some (.param k)
  tables : o.input % 8 = 0 ∧ o.input + 8*o.count = o.output ∧
    o.output + 8*o.size ≤ o.job.bytes

def Returned (o : Order) (a : Bank) :=
  ∀ k < o.size, a (.stack (o.output+8*k)) = some (o.result k)

def Copied (o : Order) (a : Bank) :=
  ∀ k < o.size, a (o.destination k) = some (o.result k)

structure Issued (f : File) (o : Order) (prior : Log) : Prop where
  call : instruction (text f) o.pc = .call o.target
  ordered : o.entry ≤ o.pc ∧ o.pc + 1 < o.copied
  visits : ∀ k ≤ o.finish, At f o.entry prior k
  states : ∃ a b c,
    prior[o.before]? = some (o.pc,a) ∧ Prepared o a ∧
    prior[o.before+1]? = some (o.pc+1,b) ∧ Returned o b ∧
    prior[o.finish]? = some (o.copied,c) ∧ Copied o c

variable {o : Order} {a b : Bank}

theorem prepared (ok : setup o a = true) (sub : Extends a b) : Prepared o b := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨input,count⟩,result⟩,size⟩,args⟩,words⟩ := ok
  exact ⟨sub _ _ input,sub _ _ count,sub _ _ result,sub _ _ size,
    CodeFacts.args.stable sub _ args,fun k bound => sub _ _ (words k bound),
    by cases o <;> decide +kernel⟩

theorem issued (ok : check f o = true) (path : Trace f o.entry i s prior)
    (later : o.copied < i) : Issued f o prior := by
  simp only [check,output,copied,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨line,call⟩,atCall⟩,returned⟩,loads⟩ := ok
  have order : o.entry ≤ o.pc ∧ o.pc + 1 < o.copied := by cases o <;> decide +kernel
  have first : o.entry + o.before = o.pc := Nat.add_sub_of_le order.1
  have last : o.entry + o.finish = o.copied := Nat.add_sub_of_le (by omega)
  have facts := through line path (by omega)
  refine ⟨call,order,fun _ h => facts _ (Nat.lt_succ_of_le h),?_⟩
  obtain ⟨a,readA,subA⟩ := facts o.before (by omega)
  obtain ⟨b,readB,subB⟩ := facts (o.before+1) (by omega)
  obtain ⟨c,readC,subC⟩ := facts o.finish (by omega)
  rw [first] at readA
  rw [← Nat.add_assoc,first] at readB
  rw [last] at readC
  exact ⟨a,b,c,readA,prepared atCall subA,readB,fun k h => subB _ _ (returned k h),
    readC,fun k h => subC _ _ (loads k h)⟩

inductive Slot where
  | usdt
  | usdc
  | kusd
  | minted

def Slot.order : Slot → Order
  | .minted => .mint
  | _ => .burn

def Slot.index : Slot → Nat
  | .usdt | .minted => 0
  | .usdc => 1
  | .kusd => 2

def Slot.label : Slot → String
  | .usdt => "usdt_out"
  | .usdc => "usdc_out"
  | .kusd => "kusd_out"
  | .minted => "minted"

def Slot.pc : Slot → Nat
  | .usdt => 276
  | .usdc => 315
  | .kusd => 354
  | .minted => 1012

def Slot.location : Slot → CodeCatalog.Place
  | .usdt => .reg 9
  | .usdc => .reg 8
  | .kusd => .reg 7
  | .minted => .stack 24

def Slot.word (slot : Slot) := slot.order.result slot.index

structure Checked (x : Loaded) (slot : Slot) : Prop where
  header : CodeTrack.header x slot.order.job = true
  index : slot.index < slot.order.size
  selected : ∃ g ∈ goals slot.order.job [], g.start = slot.pc ∧
    g.terms = [(slot.label,slot.location,slot.word)]
  reachable : ∃ s, Run x.file [] slot.order.entry slot.pc s
  selection : ∀ s prior, Trace x.file slot.order.entry slot.pc s prior →
    Issued x.file slot.order prior ∧ (slot.pc :: (prior.map Prod.fst).reverse).Nodup ∧
    (CodeTrack.inspect slot.location).run s = some slot.word

variable {x : Loaded} {files : List Loaded} {slot : Slot}

theorem Checked.run (ok : Checked x slot) (path : Run x.file [] slot.order.entry slot.pc s) :
    ∃ prior, Trace x.file slot.order.entry slot.pc s prior ∧ Issued x.file slot.order prior ∧
      (slot.pc :: (prior.map Prod.fst).reverse).Nodup ∧
      (CodeTrack.inspect slot.location).run s = some slot.word := by
  obtain ⟨log,history⟩ := traced path
  exact ⟨log,history,ok.selection s log history⟩

theorem goal (slot : Slot) :
    ∃ g ∈ goals slot.order.job [], g.start = slot.pc ∧
      g.terms = [(slot.label,slot.location,slot.word)] := by
  cases slot
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),rfl,rfl⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl,rfl⟩
  · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl,rfl⟩

def scan (x : Loaded) :=
  x.file.owner != hub || (check x.file .burn && check x.file .mint)

def All (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = hub → ∀ slot, Checked x slot

theorem verified (values : CodeTrack.All files) (paths : CodeWalk.All files)
    (ranks : CodeRanks.All files) (test : files.all scan = true) : All files := by
  intro x mem name slot
  have line : check x.file slot.order = true := by
    have both := List.all_eq_true.mp test x mem
    simp [scan,name] at both
    cases slot.order
    · exact both.1
    · exact both.2
  have job : slot.order.job ∈ jobs := by cases slot.order <;> decide +kernel
  have owner : slot.order.job.owner = x.file.owner := by rw [name]; cases slot.order <;> rfl
  obtain ⟨head,checked⟩ := CodeTrack.instanceOf values mem job owner (fun _ => true)
  have profile : CodeRecipes.profile slot.order.job (fun _ => true) = [] := by
    cases slot.order <;> rfl
  rw [profile] at checked
  obtain ⟨plan,rank⟩ := CodeRanks.instanceOf ranks mem job owner
  obtain ⟨g,used,start,term⟩ := goal slot
  have selected := CodeWalk.atImage paths mem slot.order.job (List.mem_filter.mpr ⟨job,beq_iff_eq.mpr owner⟩)
  have scenario : [] ∈ CodeRecipes.scenarios slot.order.job := by
    cases slot.order <;> exact List.mem_cons_self
  refine ⟨head,by cases slot <;> decide +kernel,goal slot,selected [] scenario slot.pc ?_,?_⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,used,start⟩))
  intro state history path
  refine ⟨issued line path (by cases slot <;> decide +kernel),
    (rank.path rank.entry path.order).2.2.2,?_⟩
  have atGoal := checked.words g used state
  rw [start] at atGoal
  exact (atGoal path.run).2 _ (by rw [term]; exact List.mem_cons_self)

end SoraSwap.CodeQuoteCalls
