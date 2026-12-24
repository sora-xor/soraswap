/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochNumeric

/-!
Execute the decoded auction words on concrete storage. Every branch is
decided by evaluating its operands, every read uses the storage at that
moment, and a private call executes the words of its callee, including the
storage it writes and the error it raises. No answer, path or case is
supplied from outside.

A loop header renames the live words. Each keeps its value under a fresh
symbol, the saved registers and the result pointer must be unchanged, and
every other word becomes unreadable. This can stop an execution but it
cannot change a value. The same holds for a field which is read again after
a call or a write to it: no word may still hold the value read before.

The host model is the one of CodeEpochNumeric: typed storage, exact numeric
services on nonnegative values and representable results. An operand
without a value, a failed service or a payment gives no result at all.
-/
namespace SoraSwap.CodeEpochExec
open CodeEpochMachine
open CodeEpochBlocks (Program)
open CodeEpochNumeric (Value Scale digits literal unary binary divide multiplyDivide compare)
open CodeEpochReplay (query)

/-- A stored word: a scalar field, or a map field with its integer or name. -/
inductive Place where
  | scalar (field : Nat)
  | row (field index : Nat)
  | order (field id : Nat)
  deriving DecidableEq, Repr

structure Memory where
  read : Place → Option Value
  /-- The definition of an asset, with its optional explicit scale. -/
  coin : Nat → Option Scale
  /-- Whether the closing trigger is enabled. -/
  armed : Bool

def Memory.write (m : Memory) (p : Place) (v : Value) : Memory :=
  {m with read := fun q => if q = p then some v else m.read q}

/-- The values of symbols: inputs, results of calls and captured reads. -/
abbrev Env := Cell → Value

def Env.set (e : Env) (c : Cell) (v : Value) : Env := fun d => if d = c then v else e d

def assign (cells : List Cell) (values : List Value) (e : Env) : Env :=
  (cells.zip values).foldr (fun p e => e.set p.1 p.2) e

def value (now : Nat) (e : Env) : Cell → Value
  | .lit i => match literal i with
    | .invalid => .label i
    | v => v
  | .raw r => .raw r
  | .height => .integer now
  | .unary op x => unary op (value now e x)
  | .binary op x y => binary op (value now e x) (value now e y)
  | .div op x y s m => divide op (value now e x) (value now e y) (value now e s) (value now e m)
  | .mulDiv op x y z s m =>
    multiplyDivide op (value now e x) (value now e y) (value now e z) (value now e s) (value now e m)
  | c => e c

def place (now : Nat) (e : Env) : Cell → Option Place
  | .lit i => some (.scalar i)
  | .key i (.encoded 1 c) => match value now e c with
    | .integer n => some (.row i n)
    | _ => none
  | .key i (.encoded 7 c) => match value now e c with
    | .name n => some (.order i n)
    | _ => none
  | _ => none

def coin (now : Nat) (e : Env) (m : Memory) (c : Cell) : Option (Option Scale) :=
  match value now e c with
  | .asset i => some (m.coin i)
  | _ => none

def host (now : Nat) (e : Env) (m : Memory) : Host
  | .lookup p => (place now e p).map fun l => (m.read l).isSome
  | .definition c => (coin now e m c).map Option.isSome
  | .explicit c => (coin now e m c).bind fun d => d.map Option.isSome
  | .test _ op a b => compare op (value now e a) (value now e b)
  | _ => none

/-- Storage and results after a private frame, or its error code. -/
abbrev Outcome := Except Nat (List Value × Memory)
abbrev Child := Frame → List Value → Memory → Option Outcome

/-- The effect of one recorded event. The host has already answered it. -/
def absorb (now : Nat) (child : Child) (e : Env) (m : Memory) : Event → Option (Except Nat (Env × Memory))
  | .lookup p => do
    let l ← place now e p
    return .ok (match m.read l with | some v => e.set (.field p) v | none => e,m)
  | .explicit c => do
    let some s ← coin now e m c | none
    return .ok (match s with | some d => e.set (.scale c) (.integer d.val) | none => e,m)
  | .write p v => do
    let .encoded _ c := v | none
    let l ← place now e p
    guard (value now e c ≠ .invalid)
    return .ok (e,m.write l (value now e c))
  | .call pc f args => do
    match ← child f (args.map (value now e)) m with
    | .error code => return .error code
    | .ok (vs,m) => return .ok (assign (results pc f.width) vs e,m)
  | .trigger _ name enabled => do
    guard (value now e name = .label 56)
    let .raw r := value now e enabled | none
    return .ok (e,{m with armed := r != 0})
  | .payment .. => none
  | .publish _ | .definition _ | .test .. => some (.ok (e,m))

def absorbAll (now : Nat) (child : Child) : List Event → Env → Memory → Option (Except Nat (Env × Memory))
  | [],e,m => some (.ok (e,m))
  | v::vs,e,m => do
    match ← absorb now child e m v with
    | .error code => return .error code
    | .ok (e,m) => absorbAll now child vs e m

/-! ## Loop headers -/

inductive Location where
  | reg (i : Nat) | slot (i : Nat)
  deriving DecidableEq, Repr

def State.at (s : State) : Location → Cell
  | .reg i => s.reg i
  | .slot i => s.mem i

/-- The words which survive a back edge: the fixed ones and the live ones. -/
structure Loop where
  fixed : List (Location × Cell)
  live : List Location

def spilled (sp first : Nat) : List (Location × Cell) :=
  [(.reg 31,.ptr sp),(.slot sp,.saved 1),(.slot (sp+16),.ptr 704)] ++
    ((saved.drop 1).zipIdx.map fun (r,i) => (.slot (sp+first+8*i),.saved r))

/-- `totals_at_tick`: first row, offset, tick, scale, lot, asks and bids. -/
def rowLoop : Loop :=
  ⟨spilled 320 56,[.reg 7,.reg 4,.reg 24,.reg 23,.reg 9,.slot 344,.slot 352]⟩

/-- `advance_clearing`: height, both scales, row count, then the best asks,
volume, bids, imbalance, first and last price, the step and the price. -/
def priceLoop : Loop :=
  ⟨spilled 208 152,[.slot 232,.slot 240,.slot 248,.slot 256,.slot 264,.slot 272,.slot 280,
    .slot 288,.slot 296,.slot 304,.slot 312,.slot 320]⟩

def loopAt (pc : Nat) : Option Loop :=
  if pc = 5695 then some rowLoop else if pc = 1090 then some priceLoop else none

def fresh (i : Nat) := Cell.parameter (8+i)

def Loop.cell (l : Loop) (p : Location) : Cell :=
  match l.fixed.lookup p with
  | some c => c
  | none => match l.live.idxOf? p with
    | some i => fresh i
    | none => .missing

/-- The state of every pass. It depends only on the loop, not on the past. -/
def Loop.state (l : Loop) (pc : Nat) : State :=
  ⟨pc,fun i => l.cell (.reg i),fun i => l.cell (.slot i),832,[]⟩

def Loop.enter (l : Loop) (s : State) : Option (List Cell) := do
  guard (l.fixed.all fun (p,c) => State.at s p == c)
  let cells := l.live.map (State.at s)
  guard (!cells.contains .missing)
  return cells

/-! ## Execution -/

inductive Stop where
  | returned (cells : List Cell)
  | aborted (table code : Nat)
  | header (pc : Nat) (cells : List Cell)
  deriving DecidableEq, Repr

/-- The end of a frame at this word, if it is a return or an abort. -/
def ending (a : Frame) (s : State) (w : Nat) : Option (Option Stop) :=
  if w = 0x48004000 ∧ s.reg 1 = .saved 1 then some do
    guard (restored a s)
    let out := (List.range a.width).map (fun i => s.mem (704+8*i))
    guard (!out.contains .missing)
    return .returned out
  else if w = 0x60000004 then some do
    let .lit table := s.reg 10 | none
    let .raw id := s.reg 11 | none
    guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
    return .aborted table id
  else none

def news (s t : State) : List Event := (t.events.take (t.events.length - s.events.length)).reverse

/-- Whether a word contains the given one. -/
def holds (x c : Cell) : Bool :=
  c == x || match c with
  | .member k | .unary _ k | .definition k _ _ | .scaleBox k _ | .scale k | .key _ k | .blob k
  | .tuple k | .field k | .encoded _ k => holds x k
  | .binary _ a b => holds x a || holds x b
  | .div _ a b c d => holds x a || holds x b || holds x c || holds x d
  | .mulDiv _ a b c d e => holds x a || holds x b || holds x c || holds x d || holds x e
  | _ => false

def area : Cell → Option Nat
  | .lit i | .key i _ => some i
  | _ => none

/-- A write to the same field or any call may change a stored value. -/
def alters (p : Cell) : Event → Bool
  | .call .. => true
  | .write q _ => area q == area p
  | _ => false

/-- A read of a field which may have changed since it was last read, while a
word still holds the old value, or a second call at the same instruction.
One symbol would then stand for two values. -/
def stale (s : State) : Event → Bool
  | .lookup p =>
    s.events.contains (.lookup p) && (s.events.takeWhile (· != .lookup p)).any (alters p) &&
      (((List.range 32).map s.reg ++ (List.range (s.next / 8)).map fun i => s.mem (8*i)).any
        fun c => holds (.field p) c || holds (.blob p) c)
  | .call pc .. => s.events.any fun | .call q .. => q == pc | _ => false
  | _ => false

/-- Run until the frame ends or reaches a loop header. -/
def drive (body : Program) (now : Nat) (child : Child) (a : Frame) :
    Nat → State → Env → Memory → Option (Except Nat (Stop × Env × Memory))
  | 0,_,_,_ => none
  | fuel+1,s,e,m => do
    let w ← body.fetch s.pc
    match ending a s w with
    | some stop => return .ok (← stop,e,m)
    | none =>
      let t ← step (host now e m) s w
      if (news s t).any (stale s) then none else
      match ← absorbAll now child (news s t) e m with
      | .error code => return .error code
      | .ok (e,m) =>
        match loopAt t.pc with
        | some l => return .ok (.header t.pc (← l.enter t),e,m)
        | none => drive body now child a fuel t e m

def nothing : Env := fun _ => .invalid

/-- Run the passes of a frame. Each header starts from its own state, with
nothing but the values of the live words. -/
def passes (body : Program) (now : Nat) (child : Child) (a : Frame) :
    Nat → State → Env → Memory → Option Outcome
  | 0,_,_,_ => none
  | n+1,s,e,m => do
    match ← drive body now child a 700 s e m with
    | .error code => return .error code
    | .ok (.returned cells,e,m) =>
      guard (!(cells.map (value now e)).contains .invalid)
      return .ok (cells.map (value now e),m)
    | .ok (.aborted table code,_,_) =>
      guard (table = 3)
      return .error code
    | .ok (.header pc cells,e,m) =>
      let l ← loopAt pc
      let vs := cells.map (value now e)
      guard (!vs.contains .invalid)
      passes body now child a n (l.state pc) (assign ((List.range vs.length).map fresh) vs nothing) m

/-- Execute one frame of the program. The first number bounds the depth of
nested calls. The deepest chain of the close has six frames. -/
def exec (body : Program) (now : Nat) : Nat → Child
  | 0,_,_,_ => none
  | depth+1,f,args,m => do
    guard (args.length = (inputs f).length)
    passes body now (exec body now depth) f 66 (initial f) (assign (inputs f) args nothing) m

/-! ## Symbolic traces

One checked trace covers every storage which gives the same answers. -/

def trace (body : Program) (a : Frame) (h : Host) : Nat → State → Option (Stop × List Event)
  | 0,_ => none
  | fuel+1,s => do
    let w ← body.fetch s.pc
    match ending a s w with
    | some stop => return (← stop,s.events.reverse)
    | none =>
      let t ← step h s w
      if (news s t).any (stale s) then none else
      match loopAt t.pc with
      | some l => return (.header t.pc (← l.enter t),t.events.reverse)
      | none => trace body a h fuel t

/-- Follow a recorded log. Each query must have the answer which the
storage gives at that point of the log. -/
def check (now : Nat) (child : Child) (h : Host) :
    List Event → Env → Memory → Option (Except Nat (Env × Memory))
  | [],e,m => some (.ok (e,m))
  | v::vs,e,m =>
    if query v = true → h v = host now e m v then
      match absorb now child e m v with
      | none => none
      | some (.error code) => some (.error code)
      | some (.ok (e,m)) => check now child h vs e m
    else none

variable {s t : State} {h k : Host} {w now fuel : Nat} {body : Program} {a : Frame} {child : Child}

/-- What one instruction can record: nothing, one event, or both queries
about one asset definition. -/
def Emitted : List Event → Prop
  | [] | [_] => True
  | [.definition c,.explicit d] => c = d
  | _ => False

/-- The step appends its events, and only the answers to its own queries
matter. An answer to the same query earlier in the frame has no influence. -/
def Appends (s : State) (f : Host → Option State) : Prop :=
  ∀ {h : Host} {t}, f h = some t → Emitted (news s t) ∧ t.events = (news s t).reverse ++ s.events ∧
    ∀ k : Host, (∀ v ∈ news s t, query v → h v = k v) → f k = some t

private theorem silent (kept : t.events = s.events) : news s t = [] := by simp [news,kept]

private theorem single {v : Event} (kept : t.events = v :: s.events) : news s t = [v] := by
  simp [news,kept]

private theorem double {u v : Event} (kept : t.events = v :: u :: s.events) :
    news s t = [u,v] := by
  simp [news,kept,show s.events.length + 1 + 1 - s.events.length = 2 by omega]

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

private theorem unasked {P : Prop} (ok : P)
    (kept : t.events = s.events ∨ ∃ v, t.events = v :: s.events) :
    Emitted (news s t) ∧ t.events = (news s t).reverse ++ s.events ∧
      ∀ k : Host, (∀ v ∈ news s t, query v → h v = k v) → P := by
  refine ⟨?_,?_,fun _ _ => ok⟩ <;>
    rcases kept with eq | ⟨v,eq⟩ <;> simp [silent,single,eq,Emitted]

private theorem asked {P : Host → Prop} (v : Event) (q : query v = true)
    (same : ∀ k : Host, h v = k v → P k) (kept : t.events = v :: s.events) :
    Emitted (news s t) ∧ t.events = (news s t).reverse ++ s.events ∧
      ∀ k : Host, (∀ v ∈ news s t, query v → h v = k v) → P k := by
  rw [single kept]
  exact ⟨trivial,kept,fun k agree => same k (agree v (by simp) q)⟩

theorem services (s : State) (w : Nat) : Appends s (fun h => service h s w) := by
  intro h t ok
  simp only [service] at ok ⊢
  split
  all_goals simp only [*,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq,
    Option.pure_def,guard] at ok ⊢
  case h_15 =>
    obtain ⟨token,g,found,hit,eq⟩ := ok
    cases found <;> simp only [Bool.false_eq_true,ite_false,ite_true,Option.bind_eq_some_iff,
      Option.some.injEq] at eq
    · subst t
      refine asked (.definition (s.reg 11)) rfl (fun k same => ?_) rfl
      exact ⟨token,g,false,by rw [← same]; exact hit,rfl⟩
    · obtain ⟨mode,read,rfl⟩ := eq
      rw [double (u := .definition (s.reg 11)) (v := .explicit (s.reg 11)) rfl]
      refine ⟨rfl,rfl,fun k agree => ?_⟩
      refine ⟨token,g,true,by rw [← agree _ (by simp) rfl]; exact hit,?_⟩
      simp [← agree (.explicit (s.reg 11)) (by simp) rfl,read]
  all_goals try (
    refine unasked ok ?_
    repeat' first | contradiction | split at ok
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [State.reply,State.put,State.record])
  case h_20 =>
    obtain ⟨i,known,found,hit,rfl⟩ := ok
    exact asked (.lookup (s.reg 10)) rfl
      (fun k same => ⟨i,known,found,same.symm.trans hit,rfl⟩) rfl
  all_goals
    obtain ⟨verdict,hit,rfl⟩ := ok
    exact asked (.test (s.pc-1) _ (s.reg 10) (s.reg 11)) rfl
      (fun k same => ⟨verdict,same.symm.trans hit,rfl⟩) rfl

theorem steps (s : State) (w : Nat) : Appends s (fun h => step h s w) := by
  intro h t ok
  cases read : CodeC10Word.decode w
  · simp [step,read] at ok
  rename_i i
  simp only [step,read,Option.bind_eq_bind,Option.bind_some,execute] at ok ⊢
  split
  all_goals simp only [*] at ok ⊢
  all_goals try exact services {s with pc := s.pc + 1} _ ok
  all_goals
    refine unasked (by first | exact ok | trivial) ?_
    try simp only [call,store,Option.bind_eq_bind,Option.pure_def] at ok
    iterate 3 (all_goals try split at ok)
    all_goals try simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    all_goals grind [State.put,State.record]

/-- Events which the storage has already answered, at the start of a step,
are answered in the same way one after another. -/
private theorem together {e : Env} {m : Memory} {new vs : List Event}
    {r : Except Nat (Env × Memory)} (emitted : Emitted new)
    (ok : check now child h (new ++ vs) e m = some r) :
    (∀ v ∈ new, query v → h v = host now e m v) ∧
    ∃ q, absorbAll now child new e m = some q ∧
      match q with
      | .error code => r = .error code
      | .ok (e,m) => check now child h vs e m = some r := by
  match new with
  | [] => exact ⟨by simp,_,rfl,ok⟩
  | [v] =>
    simp only [List.cons_append,List.nil_append,check] at ok
    split at ok
    · rename_i same
      refine ⟨by simpa using same,?_⟩
      simp only [absorbAll,Option.bind_eq_bind]
      cases hit : absorb now child e m v with
      | none => simp [hit] at ok
      | some q =>
        cases q with
        | error code => simp only [hit,Option.some.injEq] at ok; exact ⟨_,rfl,ok.symm⟩
        | ok q => simp only [hit] at ok; exact ⟨_,rfl,ok⟩
    · contradiction
  | [.definition c,.explicit d] =>
    simp only [Emitted] at emitted
    subst d
    simp only [List.cons_append,List.nil_append,check,absorb] at ok
    split at ok <;> try contradiction
    rename_i first
    split at ok <;> try contradiction
    rename_i second
    refine ⟨by simpa using ⟨first,second⟩,?_⟩
    simp only [absorbAll,absorb,Option.bind_eq_bind,Option.bind_some]
    cases known : coin now e m c with
    | none => simp [known] at ok
    | some found =>
      cases found with
      | none => simp [known] at ok
      | some scale =>
        simp only [known,Option.bind_some] at ok ⊢
        exact ⟨_,rfl,ok⟩

private theorem grows {stop : Stop} {log : List Event}
    (ran : trace body a h fuel s = some (stop,log)) : ∃ rest, log = s.events.reverse ++ rest := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
    obtain ⟨w,_,ran⟩ := ran
    split at ran
    · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨_,_,_,rfl⟩ := ran
      exact ⟨[],by simp⟩
    · simp only [Option.bind_eq_some_iff] at ran
      obtain ⟨t,next,ran⟩ := ran
      have kept := (steps s w next).2.1
      split at ran
      · contradiction
      split at ran
      · simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨_,_,_,rfl⟩ := ran
        exact ⟨news s t,by rw [kept]; simp⟩
      · obtain ⟨rest,rfl⟩ := ih ran
        exact ⟨news s t ++ rest,by rw [kept]; simp⟩

def reach (stop : Stop) : Except Nat (Env × Memory) → Except Nat (Stop × Env × Memory)
  | .error code => .error code
  | .ok (e,m) => .ok (stop,e,m)

/-- A symbolic trace whose recorded queries have the answers of the storage
is the execution on that storage. -/
theorem driven {e : Env} {m : Memory} {stop : Stop} {log rest : List Event}
    {r : Except Nat (Env × Memory)} (ran : trace body a h fuel s = some (stop,log))
    (joined : log = s.events.reverse ++ rest) (ok : check now child h rest e m = some r) :
    drive body now child a fuel s e m = some (reach stop r) := by
  induction fuel generalizing s rest e m with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at ran
    rw [drive]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
    obtain ⟨w,fetched,ran⟩ := ran
    simp only [fetched,Option.bind_eq_bind,Option.bind_some]
    cases over : ending a s w with
    | some done =>
      simp only [over,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at ran ⊢
      obtain ⟨_,rfl,rfl,rfl⟩ := ran
      obtain rfl : rest = [] := by simpa using joined
      simp only [check,Option.some.injEq] at ok
      subst r
      exact ⟨_,rfl,rfl⟩
    | none =>
      simp only [over,Option.bind_eq_some_iff] at ran
      obtain ⟨t,next,ran⟩ := ran
      obtain ⟨emitted,kept,agree⟩ := steps s w next
      split at ran
      · contradiction
      rename_i clean
      cases top : loopAt t.pc with
      | some l =>
        simp only [top,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
          Prod.mk.injEq] at ran
        obtain ⟨cells,entered,rfl,rfl⟩ := ran
        obtain rfl : news s t = rest := by rw [kept] at joined; simpa using joined
        obtain ⟨answers,q,absorbed,tail⟩ := together (vs := []) emitted (by simpa using ok)
        have moved : step (host now e m) s w = some t := agree _ answers
        simp only [moved,absorbed,Option.bind_some,clean,Bool.false_eq_true,ite_false]
        cases q with
        | error code => simp only at tail; subst r; rfl
        | ok q =>
          simp only [check,Option.some.injEq] at tail
          subst r
          simp only [top,entered,Option.bind_some]
          rfl
      | none =>
        simp only [top] at ran
        obtain ⟨more,rfl⟩ := grows ran
        obtain rfl : news s t ++ more = rest := by
          rw [kept] at joined; simpa using joined
        obtain ⟨answers,q,absorbed,tail⟩ := together emitted ok
        have moved : step (host now e m) s w = some t := agree _ answers
        simp only [moved,absorbed,Option.bind_some,clean,Bool.false_eq_true,ite_false]
        cases q with
        | error code => simp only at tail; subst r; rfl
        | ok q => simp only [top]; exact ih ran rfl tail

/-- What the end of a frame means for its caller. -/
def settle (now : Nat) (stop : Stop) : Except Nat (Env × Memory) → Option Outcome
  | .error code => some (.error code)
  | .ok (e,m) => match stop with
    | .returned cells =>
      if (cells.map (value now e)).contains .invalid then none
      else some (.ok (cells.map (value now e),m))
    | .aborted table code => if table = 3 then some (.error code) else none
    | .header .. => none

/-- The last pass of a frame, from one trace. -/
theorem last {n : Nat} {e : Env} {m : Memory} {stop : Stop} {log : List Event} {r : Outcome}
    (ran : trace body a h 700 s = some (stop,log)) (start : s.events = [])
    (ok : (check now child h log e m).bind (settle now stop) = some r) :
    passes body now child a (n+1) s e m = some r := by
  obtain ⟨q,checked,ends⟩ := Option.bind_eq_some_iff.mp ok
  simp only [passes,driven ran (by simp [start]) checked,Option.bind_eq_bind,Option.bind_some]
  cases q with
  | error code => simpa [reach,settle] using ends
  | ok q =>
    cases stop with
    | returned cells =>
      simp only [settle] at ends
      split at ends
      · contradiction
      · rename_i valid
        simp only [Bool.not_eq_true] at valid
        simpa only [reach,guard,valid,Bool.not_false,ite_true,Option.pure_def,
          Option.bind_some] using ends
    | aborted table code =>
      simp only [settle] at ends
      split at ends
      · rename_i eq
        simpa [reach,guard,eq] using ends
      · contradiction
    | header => contradiction

/-- The values which a loop header carries into the next pass. -/
def carry (now : Nat) (cells : List Cell) : Except Nat (Env × Memory) → Option (List Value × Memory)
  | .error _ => none
  | .ok (e,m) =>
    if (cells.map (value now e)).contains .invalid then none else some (cells.map (value now e),m)

/-- The words of a pass, given their values. -/
def loaded (vs : List Value) : Env := assign ((List.range vs.length).map fresh) vs nothing

/-- A pass which ends at a loop header, and the passes after it. -/
theorem again {n pc : Nat} {e : Env} {m k : Memory} {cells : List Cell} {log : List Event}
    {l : Loop} {vs : List Value} (ran : trace body a h 700 s = some (.header pc cells,log))
    (start : s.events = []) (top : loopAt pc = some l)
    (ok : (check now child h log e m).bind (carry now cells) = some (vs,k)) :
    passes body now child a (n+1) s e m =
      passes body now child a n (l.state pc) (loaded vs) k := by
  obtain ⟨q,checked,moves⟩ := Option.bind_eq_some_iff.mp ok
  cases q with
  | error => contradiction
  | ok q =>
    simp only [carry] at moves
    split at moves
    · contradiction
    rename_i valid
    simp only [Bool.not_eq_true] at valid
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj moves)
    rw [passes]
    simp only [driven ran (by simp [start]) checked,reach,top,valid,guard,Option.bind_eq_bind,
      Option.bind_some,Bool.not_false,ite_true,Option.pure_def,loaded]

theorem entered {depth : Nat} {args : List Value} {m : Memory}
    (size : args.length = (inputs a).length) :
    exec body now (depth+1) a args m =
      passes body now (exec body now depth) a 66 (initial a) (assign (inputs a) args nothing) m := by
  simp only [exec,size,guard,ite_true,Option.bind_eq_bind]
  rfl

/-- A frame without a loop. -/
theorem complete {depth : Nat} {args : List Value} {m : Memory} {stop : Stop}
    {log : List Event} {r : Outcome} (ran : trace body a h 700 (initial a) = some (stop,log))
    (size : args.length = (inputs a).length)
    (ok : (check now (exec body now depth) h log (assign (inputs a) args nothing) m).bind
      (settle now stop) = some r) :
    exec body now (depth+1) a args m = some r := by
  rw [entered size]
  exact last ran rfl ok

end SoraSwap.CodeEpochExec
