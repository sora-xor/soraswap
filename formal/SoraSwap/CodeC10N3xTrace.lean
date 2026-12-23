/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xBatch

/-!
A control table for N3x. The observable instructions are principal
services and dispatches. Private calls push actual return addresses.
The closure check includes helpers called by other helpers.
-/
namespace SoraSwap.CodeC10N3xTrace
open CodeC10Image (File text header)
open CodeC10Control (instruction)
open CodeC10Policy (Loaded)
open CodeFlow (Text State Inst edges need)
open CodeC10Flow (Step)
open CodeRecipes (hub)
open N3xExecution.Projection

abbrev Writes := List (Nat × Nat)
abbrev Choices := Nat → Bool
abbrev Forecast := Writes × Bool

inductive Mark where
  | next
  | branch (destination : Nat)
  | service (id : Nat)
  | reject
  | finish
  deriving DecidableEq

/-- Absolute word addresses. An assertion jumps over an error path on
success. A transfer jumps over its publication and service on zero. -/
def table : List (Nat × Mark) := [
  (62,.reject),
  (287,.branch 291),(290,.reject),(310,.service 0x23),
  (314,.branch 349),(348,.service 0x2c),
  (352,.branch 387),(386,.service 0x2c),
  (390,.branch 425),(424,.service 0x2c),(615,.finish),
  (678,.branch 682),(681,.reject),
  (712,.branch 747),(746,.service 0x2c),
  (750,.branch 785),(784,.service 0x2c),
  (788,.branch 823),(822,.service 0x2c),(837,.finish),
  (926,.branch 930),(929,.reject),
  (933,.branch 968),(967,.service 0x2c),
  (971,.branch 1006),(1005,.service 0x2c),
  (1009,.branch 1044),(1043,.service 0x2c),
  (1063,.service 0x22),(1241,.finish)]

def atPC (i : Nat) : List (Nat × Mark) → Mark
  | [] => .next
  | (p,m) :: rest => if p < i then atPC i rest else if p = i then m else .next

def prepend (log : Writes) (f : Forecast) : Forecast := (log ++ f.1,f.2)

def predict (choose : Choices) (i : Nat) : List (Nat × Mark) → Forecast
  | [] => ([],false)
  | (p,m) :: rest =>
    if p < i then predict choose i rest else
    match m with
    | .next => predict choose (p+1) rest
    | .branch d => predict choose (if choose p then d else p+1) rest
    | .service id => prepend [(p,id)] (predict choose (p+1) rest)
    | .reject => ([],false)
    | .finish => ([],true)

def advance (choose : Choices) (i : Nat) (what : Mark) (cont : Nat → Forecast) :=
  match what with
  | .next => cont (i+1)
  | .branch d => cont (if choose i then d else i+1)
  | .service id => prepend [(i,id)] (cont (i+1))
  | .reject => ([],false)
  | .finish => ([],true)

def forward (i : Nat) : Mark → Bool
  | .branch d => decide (i < d)
  | _ => true

theorem unfoldPredict (choose : Choices) (i : Nat) (rows : List (Nat × Mark))
    (ordered : forward i (atPC i rows) = true) :
    predict choose i rows = advance choose i (atPC i rows) (fun j => predict choose j rows) := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨p,m⟩
    rw [atPC] at ordered ⊢
    split at ordered
    · rename_i h
      have eq (j : Nat) (gt : p < j) :
          predict choose j ((p,m)::xs) = predict choose j xs := by simp [predict,gt]
      rw [eq i h,ite_eq_left h,ih ordered]
      cases mark : atPC i xs with
      | branch d =>
        rw [mark,forward,decide_eq_true_eq] at ordered
        exact (eq _ (show p < (if choose i then d else i+1) by split <;> omega)).symm
      | _ => simp only [advance,eq (i+1) (by omega)]
    · rename_i h
      rw [ite_eq_right h]
      by_cases same : p = i
      · subst p
        rw [ite_eq_left rfl] at ordered ⊢
        cases m with
        | branch d =>
          have lt : i < d := of_decide_eq_true ordered
          cases flag : choose i <;> simp [advance,predict,flag,lt]
        | _ => simp [advance,predict]
      · simp [h,same,advance,predict,show ¬ p < i+1 by omega]

def forecast (choose : Choices) (i : Nat) := predict choose i table

def region (i : Nat) := (234 ≤ i && i ≤ 1241) || (57 ≤ i && i ≤ 62)
def hidden (i : Nat) := i < 234 || 1241 < i

def record (i : Nat) : Inst → Writes
  | .host id => if need id = 0 then [] else [(i,id)]
  | _ => []

/-- Unmarked caller instructions advance one word on normal return.
The three backward jumps are permitted only to the abort sequence. -/
def kind : Inst → Option Mark
  | .next | .call _ => some .next
  | .branch d => some (.branch d)
  | .ret => some .finish
  | .jump 57 => some .reject
  | .host id => if id = 4 then some .reject else if need id = 0 then some .next else some (.service id)
  | _ => none

def outer (i : Nat) (ins : Inst) :=
  let mark := atPC i table
  decide (kind ins = some mark) && forward i mark &&
    match ins with
    | .call d => hidden d && region (i+1)
    | _ => (edges i ins).all region

def quiet (i : Nat) (ins : Inst) :=
  (record i ins).isEmpty && (edges i ins).all hidden

def row (t : Text) (i : Nat) :=
  let ins := instruction t i
  (edges i ins).all (fun j => j < t.size) &&
  (!region i || outer i ins) && (!hidden i || quiet i ins)

def roots : List (String × Nat) := [("burn_and_redeem",234),("claim_fees",616),
  ("deposit_and_mint",838),("set_target_tolerance_bps",2871)]

def check (f : File) :=
  (roots.all fun r => (r.1,4*r.2) ∈ CodeC10Header.entries (header f) && r.2 < (text f).size) &&
    (List.range (text f).size).all (row (text f))

structure Valid (t : Text) : Prop where
  live : ∀ i, i < t.size → ∀ j ∈ edges i (instruction t i), j < t.size
  body : ∀ i, i < t.size → region i = true → outer i (instruction t i) = true
  callees : ∀ i, i < t.size → hidden i = true → record i (instruction t i) = [] ∧
    ∀ j ∈ edges i (instruction t i), hidden j = true

structure Verified (f : File) : Prop where
  entries : ∀ r ∈ roots, (r.1,4*r.2) ∈ CodeC10Header.entries (header f) ∧ r.2 < (text f).size
  valid : Valid (text f)

def All (files : List Loaded) := ∀ x ∈ files, x.file.owner = hub → Verified x.file
def scan (x : Loaded) := x.file.owner != hub || check x.file

theorem verified {files : List Loaded} (good : files.all scan = true) : All files := by
  intro x mem owner
  have ok := List.all_eq_true.mp good _ mem
  simp only [scan,owner,bne_self_eq_false,Bool.false_or,check,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,decide_eq_true_eq] at ok
  have every := ok.2
  simp only [row,quiet,List.all_eq_true,List.isEmpty_iff,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at every
  exact ⟨ok.1,fun i hi => (every i hi).1.1,fun i hi h =>
    (every i hi).1.2.resolve_left (by simp [h]),fun i hi h =>
      (every i hi).2.resolve_left (by simp [h])⟩

variable {t : Text} {i j d : Nat} {ins : Inst} {choose : Choices}

def outcome (choose : Choices) (i : Nat) (ins : Inst) (j : Nat) :=
  ∀ d, ins = .branch d → j = if choose i then d else i+1

theorem progress (choose : Choices) (ok : outer i ins = true) :
    forecast choose i = advance choose i (atPC i table) (forecast choose) ∧
    kind ins = some (atPC i table) := by
  simp only [outer,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨unfoldPredict _ _ _ ok.1.2,ok.1.1⟩

theorem ordinary (ok : outer i ins = true) (plain : ∀ dst, ins ≠ .call dst)
    (edge : j ∈ edges i ins) (selected : outcome choose i ins j) :
    region j = true ∧ forecast choose i = prepend (record i ins) (forecast choose j) := by
  have next : region j = true := by
    simp only [outer,Bool.and_eq_true] at ok
    cases ins <;> first | exact List.all_eq_true.mp ok.2 _ edge | exact (plain _ rfl).elim
  obtain ⟨eq,name⟩ := progress choose ok
  rw [eq,← Option.getD_some (a := atPC i table) (b := Mark.next),← name]
  refine ⟨next,?_⟩
  cases ins with
  | bad | ret | halt => simp [edges] at edge
  | call d => exact (plain d rfl).elim
  | next =>
    have : j = i+1 := by simpa [edges] using edge
    subst j
    rfl
  | branch d =>
    rw [selected d rfl]
    rfl
  | jump dst =>
    have hit : dst = 57 := by
      by_cases yes : dst = 57
      · exact yes
      simp [kind,yes] at name
    have same : j = dst := by simpa [edges] using edge
    subst dst j
    rfl
  | host id =>
    by_cases abort : id = 4
    · simp [edges,abort] at edge
    have same : j = i+1 := by simpa [edges,abort] using edge
    subst j
    have label : kind (.host id) = if need id = 0 then some .next else some (.service id) := by
      simp [kind,abort]
    rw [label]
    by_cases zero : need id = 0 <;> simp [record,zero,advance,prepend]

def Safe (t : Text) (i : Nat) : List Nat → Prop
  | [] => i < t.size ∧ region i = true
  | r :: rest => i < t.size ∧ hidden i = true ∧ Safe t r rest

def remaining (choose : Choices) (i : Nat) : List Nat → Forecast
  | [] => forecast choose i
  | r :: rest => remaining choose r rest

def emit (t : Text) (s : State) := record s.pc (instruction t s.pc)

/-- Only the caller's conditionals need a choice. A helper may take any
path allowed by the control relation, including nested calls and errors. -/
def Follows (t : Text) (choose : Choices) (s u : State) :=
  s.stack = [] → outcome choose s.pc (instruction t s.pc) u.pc

variable {s u : State}

theorem step (ok : Valid t) (safe : Safe t s.pc s.stack)
    (go : Step t s u) (selected : Follows t choose s u) :
    Safe t u.pc u.stack ∧ remaining choose s.pc s.stack =
      prepend (emit t s) (remaining choose u.pc u.stack) := by
  cases go with
  | @ordinary a b stack plain edge =>
    cases stack with
    | nil =>
      change a < t.size ∧ region a = true at safe
      obtain ⟨inside,eq⟩ := ordinary (ok.body a safe.1 safe.2) plain edge (selected rfl)
      exact ⟨⟨ok.live a safe.1 _ edge,inside⟩,eq⟩
    | cons r rs =>
      change a < t.size ∧ hidden a = true ∧ Safe t r rs at safe
      obtain ⟨none,bound⟩ := ok.callees a safe.1 safe.2.1
      exact ⟨⟨ok.live a safe.1 _ edge,bound _ edge,safe.2.2⟩,by simp [emit,none,remaining,prepend]⟩
  | @enter a dest stack call =>
    have child : dest ∈ edges a (instruction t a) := by simp [call,edges]
    have after : a+1 ∈ edges a (instruction t a) := by simp [call,edges]
    cases stack with
    | nil =>
      change a < t.size ∧ region a = true at safe
      have body := ok.body a safe.1 safe.2
      rw [call] at body
      obtain ⟨eq,name⟩ := progress choose body
      have next : atPC a table = .next := (Option.some.inj name).symm
      rw [next] at eq
      simp only [outer,Bool.and_eq_true] at body
      exact ⟨⟨ok.live a safe.1 _ child,body.2.1,ok.live a safe.1 _ after,body.2.2⟩,
        by simpa [remaining,emit,call,record,prepend,advance] using eq⟩
    | cons r rs =>
      change a < t.size ∧ hidden a = true ∧ Safe t r rs at safe
      obtain ⟨none,bound⟩ := ok.callees a safe.1 safe.2.1
      exact ⟨⟨ok.live a safe.1 _ child,bound _ child,ok.live a safe.1 _ after,bound _ after,
        safe.2.2⟩,by simp [emit,none,remaining,prepend]⟩
  | @leave a b stack ret =>
    change a < t.size ∧ hidden a = true ∧ Safe t b stack at safe
    exact ⟨safe.2.2,by simp [emit,remaining,ret,record,prepend]⟩

inductive Run (t : Text) (choose : Choices) (root : Nat) : State → Writes → Prop where
  | initial : Run t choose root ⟨root,[]⟩ []
  | more {s u log} : Run t choose root s log → Step t s u → Follows t choose s u →
    Run t choose root u (log ++ emit t s)

variable {root : Nat} {log : Writes}

theorem Run.physical (run : Run t choose root s log) : CodeC10Flow.Run t root s := by
  induction run with
  | initial => exact .start
  | more _ go _ ih => exact .step ih go

theorem Run.prefixInfo (ok : Valid t) (live : root < t.size) (writer : region root = true)
    (run : Run t choose root s log) :
    Safe t s.pc s.stack ∧
    forecast choose root = prepend log (remaining choose s.pc s.stack) := by
  induction run with
  | initial => exact ⟨⟨live,writer⟩,rfl⟩
  | more _ edge bound ih =>
    obtain ⟨safe,eq⟩ := step ok ih.1 edge bound
    exact ⟨safe,by rw [ih.2,eq]; simp [prepend]⟩

theorem Run.finished (ok : Valid t) (live : root < t.size) (writer : region root = true)
    (run : Run t choose root ⟨i,[]⟩ log) (done : instruction t i = .ret) :
    forecast choose root = (log,true) := by
  obtain ⟨safe,eq⟩ := run.prefixInfo ok live writer
  change i < t.size ∧ region i = true at safe
  have body := ok.body i safe.1 safe.2
  rw [done] at body
  obtain ⟨last,kindEq⟩ := progress choose body
  have final : atPC i table = .finish := (Option.some.inj kindEq).symm
  simpa only [remaining,last,final,advance,prepend,List.append_nil] using eq

/-- None of the other functions in this image, including the tolerance
setter, can add a principal service or dispatch to a nested contract. -/
def Silent (t : Text) (i : Nat) : List Nat → Prop
  | [] => i < t.size ∧ hidden i = true
  | r :: rest => i < t.size ∧ hidden i = true ∧ Silent t r rest

theorem silentStep (ok : Valid t) (safe : Silent t s.pc s.stack) (go : Step t s u) :
    Silent t u.pc u.stack ∧ emit t s = [] := by
  cases go with
  | @ordinary a b stack _ edge =>
    cases stack <;> simp only [Silent] at safe ⊢
    · obtain ⟨none,within⟩ := ok.callees a safe.1 safe.2
      exact ⟨⟨ok.live a safe.1 _ edge,within _ edge⟩,none⟩
    · obtain ⟨none,within⟩ := ok.callees a safe.1 safe.2.1
      exact ⟨⟨ok.live a safe.1 _ edge,within _ edge,safe.2.2⟩,none⟩
  | @enter a dest stack call =>
    have child : dest ∈ edges a (instruction t a) := by simp [call,edges]
    have after : a+1 ∈ edges a (instruction t a) := by simp [call,edges]
    cases stack <;> simp only [Silent] at safe ⊢
    · obtain ⟨none,within⟩ := ok.callees a safe.1 safe.2
      exact ⟨⟨ok.live a safe.1 _ child,within _ child,ok.live a safe.1 _ after,within _ after⟩,none⟩
    · obtain ⟨none,within⟩ := ok.callees a safe.1 safe.2.1
      exact ⟨⟨ok.live a safe.1 _ child,within _ child,ok.live a safe.1 _ after,within _ after,
        safe.2.2⟩,none⟩
  | @leave a b stack ret =>
    change a < t.size ∧ hidden a = true ∧ Silent t b stack at safe
    exact ⟨safe.2.2,(ok.callees a safe.1 safe.2.1).1⟩

theorem Run.silent (ok : Valid t) (live : root < t.size) (other : hidden root = true)
    (run : Run t choose root s log) : Silent t s.pc s.stack ∧ log = [] := by
  induction run with
  | initial => exact ⟨⟨live,other⟩,rfl⟩
  | more _ edge _ ih =>
    obtain ⟨safe,none⟩ := silentStep ok ih.1 edge
    exact ⟨safe,by rw [none,ih.2]; rfl⟩

def leg (skip : Bool) (site : Nat) : Writes := if skip then [] else [(site,0x2c)]

def three (choose : Choices) (first : Nat) : Writes :=
  leg (choose first) (first+34) ++ leg (choose (first+38)) (first+72) ++
    leg (choose (first+76)) (first+110)

def guarded (ok : Bool) (visits : Writes) : Forecast :=
  if ok then (visits,true) else ([],false)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem burn (choose : Choices) :
    forecast choose 234 = guarded (choose 287) ((310,0x23) :: three choose 314) := by
  cases a : choose 287 <;> cases b : choose 314 <;> cases d : choose 352 <;> cases e : choose 390 <;>
    simp +decide [forecast,table,predict,guarded,three,leg,prepend,a,b,d,e]

theorem claim (choose : Choices) :
    forecast choose 616 = guarded (choose 678) (three choose 712) := by
  cases a : choose 678 <;> cases b : choose 712 <;> cases d : choose 750 <;> cases e : choose 788 <;>
    simp +decide [forecast,table,predict,guarded,three,leg,prepend,a,b,d,e]

theorem deposit (choose : Choices) :
    forecast choose 838 = guarded (choose 926) (three choose 933 ++ [(1063,0x22)]) := by
  cases a : choose 926 <;> cases b : choose 933 <;> cases d : choose 971 <;> cases e : choose 1009 <;>
    simp +decide [forecast,table,predict,guarded,three,leg,prepend,a,b,d,e]

open CodeC10N3xBatch (batch card Site)
variable {n : Nat} {c : Config n} {book : Book} {input : Input n} {ctx : Context n}
  {f : File}

def entry : Input n → Nat
  | .deposit .. => 838
  | .burn .. => 234
  | .claimFees .. => 616
  | .tolerance .. => 2871

def method : Input n → String
  | .deposit .. => "deposit_and_mint"
  | .burn .. => "burn_and_redeem"
  | .claimFees .. => "claim_fees"
  | .tolerance .. => "set_target_tolerance_bps"

theorem entrypoint (ok : Verified f) (input : Input n) :
    (method input,4 * entry input) ∈ CodeC10Header.entries (header f) ∧
      entry input < (text f).size :=
  ok.entries (method input,entry input) (by cases input <;> simp [entry,method,roots])

def decisions (choose : Choices) (pc a b d : Nat) : Prop :=
  choose pc = decide (a = 0) ∧ choose (pc+38) = decide (b = 0) ∧ choose (pc+76) = decide (d = 0)

def Compared (c : Config n) (book : Book) (choose : Choices) : Input n → Prop
  | .deposit x y z => decisions choose 933 x y z
  | .burn q =>
    let out := amounts c book q
    decisions choose 314 out.1 out.2.1 out.2.2
  | .claimFees _ =>
    decisions choose 712 book.basket.a.fees book.basket.b.fees book.basket.c.fees
  | .tolerance _ => True

def accepted (choose : Choices) : Input n → Bool
  | .deposit .. => choose 926
  | .burn .. => choose 287
  | .claimFees .. => choose 678
  | .tolerance .. => true

def location (i : Site) := ((card i).pc,CodePolicy.number (card i).op)
def visits (c : Config n) (ctx : Context n) (book : Book) (input : Input n) :=
  ((batch c ctx book input).map Prod.fst).map location

theorem moves {a b d : Nat} (first : Nat) (skip : decisions choose first a b d)
    (i j k : Site) (h : N3xLedger.Hub n) (src dst : Fin n)
    (one : location i = (first+34,0x2c)) (two : location j = (first+72,0x2c))
    (three' : location k = (first+110,0x2c)) :
    three choose first =
      ((CodeC10N3xBatch.send i j k h src dst a b d).map Prod.fst).map location := by
  obtain ⟨x,y,z⟩ := skip
  simp only [three,x,y,z,leg,decide_eq_true_eq,CodeC10N3xBatch.send,N3xLedger.move,
    List.map_append]
  by_cases e : a = 0 <;> by_cases g : b = 0 <;> by_cases l : d = 0 <;>
    simp [e,g,l,Nat.pos_iff_ne_zero,one,two,three']

theorem predicted (cmp : Compared c book choose input) (writer : region (entry input) = true)
    (ctx : Context n) :
    forecast choose (entry input) = guarded (accepted choose input) (visits c ctx book input) := by
  cases input with
  | tolerance => contradiction
  | deposit a b d =>
    rw [entry,deposit,visits,batch,List.map_append,List.map_append,
      moves 933 cmp .inA .inB .inC c.hub ctx.actor c.hub.vault rfl rfl rfl]
    rfl
  | burn q =>
    rw [entry,burn,visits,batch,List.map_cons,List.map_cons,
      moves 314 cmp .outA .outB .outC c.hub c.hub.vault ctx.actor rfl rfl rfl]
    rfl
  | claimFees toAccount =>
    rw [entry,claim,visits,batch,
      moves 712 cmp .feeA .feeB .feeC c.hub c.hub.vault toAccount rfl rfl rfl]
    rfl

theorem partialWrites (ok : Verified f) (cmp : Compared c book choose input)
    (run : Run (text f) choose (entry input) s log) (ctx : Context n) :
    List.IsPrefix log (visits c ctx book input) ∧ (accepted choose input = false → log = []) := by
  have live := (entrypoint ok input).2
  by_cases main : region (entry input) = true
  · have eq := (run.prefixInfo ok.valid live main).2
    rw [predicted cmp main ctx] at eq
    cases affirmative : accepted choose input with
    | false =>
      rw [affirmative,guarded] at eq
      have empty := (List.append_eq_nil_iff.mp (congrArg Prod.fst eq.symm)).1
      simp [empty]
    | true =>
      rw [affirmative,guarded] at eq
      exact ⟨⟨_,congrArg Prod.fst eq.symm⟩,by simp⟩
  · have outside : hidden (entry input) = true := by
      cases input <;> first | contradiction | rfl
    simp [(run.silent ok.valid live outside).2]

theorem complete (ok : Verified f) (cmp : Compared c book choose input)
    (run : Run (text f) choose (entry input) ⟨i,[]⟩ log) (done : instruction (text f) i = .ret)
    (ctx : Context n) :
    accepted choose input = true ∧ log = visits c ctx book input := by
  have live := (entrypoint ok input).2
  by_cases main : region (entry input) = true
  · have eq := run.finished ok.valid live main done
    rw [predicted cmp main ctx] at eq
    cases affirmative : accepted choose input <;> rw [affirmative,guarded] at eq
    · simp at eq
    · exact ⟨rfl,(Prod.mk.inj eq).1.symm⟩
  · have outside : hidden (entry input) = true := by
      cases input <;> first | contradiction | rfl
    rw [(run.silent ok.valid live outside).2]
    cases input <;> first | contradiction | exact ⟨rfl,rfl⟩

end SoraSwap.CodeC10N3xTrace
