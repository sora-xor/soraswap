/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Activation

/-!
Track the authority at the N3x user operands. Calls in the two public
methods need a returning execution of the decoded callee. The tracked
register can change arbitrarily inside a nested call. While the word
is on the stack, nested frames, output pointers and the host must
respect the active slot. All paths to normal returns are checked.
-/
namespace SoraSwap.CodeC10Authority
open CodeFlow (Text fetch edges)
open CodeC10Word (decode)
open CodeC10Control (instruction)
open CodeC10Image (text)
open CodeC10Policy (Loaded)
open CodeCatalog (Card)

/-- The private control graph resumes at the instruction after a call.
    An abort, RET or halt has no ordinary successor. -/
def next (t : Text) (i : Nat) :=
  match instruction t i with
  | .call _ => [i+1]
  | op => edges i op

/-- Overapproximation of clobbers. Every returning private call can
    change the tracked register. Its own frame pointer must unwind. -/
def changes (w r : Nat) :=
  match decode w with
  | some (.immediate _ d ..) | some (.literal _ d ..) | some (.three _ d ..)
  | some (.two _ d ..) | some (.rotate _ d ..) => d == r
  | some (.jal link _) => link != 0 && r != 31
  | some (.jump link _) => link && r != 31
  | some (.syscall _) => 10 ≤ r && r ≤ 15
  | some _ => false
  | none => true

def save (r off : Nat) (w : Nat) := decide (decode w = some (.store r 31 off))
def reload (r off : Nat) (w : Nat) := decide (decode w = some (.immediate 0x30 r 31 off))

/-- Only stores through the stack pointer can target the isolated slot.
    Check byte intervals, including unaligned stores. -/
def clear (off w : Nat) :=
  match decode w with
  | some (.store _ 31 n) => decide (n + 8 ≤ off ∨ (off : Int) + 8 ≤ n)
  | _ => true

structure Frame where
  entry : Nat
  last : Nat
  ret : Nat
  store : Nat
  load : Nat
  offset : Nat
  size : Nat

def frame (r d : Nat) : Frame :=
  match d with
  | 63 => if r = 23 then ⟨63,99,99,66,96,24,48⟩ else ⟨63,99,99,0,0,0,48⟩
  | 136 => ⟨136,188,188,139,183,24,64⟩
  | 2651 => ⟨2651,2870,2870,2662,2866,88,160⟩
  | 1964 => ⟨1964,2369,2325,1973,2319,136,208⟩
  | _ => ⟨0,0,0,0,0,0,0⟩

/-- Include the abort block and the out-of-line arm after the deposit RET. -/
def region (lo hi i : Nat) := (lo ≤ i && i ≤ hi) || (57 ≤ i && i ≤ 62)
def pcs (lo hi : Nat) := List.range' lo (hi+1-lo) ++ List.range' 57 6
def parked (p : Frame) (i : Nat) :=
  p.store != 0 && (i < p.entry || (p.store < i && (i ≤ p.load || p.ret < i)))

def move (p : Frame) (r i j w : Nat) :=
  if parked p i then
    if parked p j then clear p.offset w else reload r p.offset w
  else if parked p j then save r p.offset w else !changes w r

def row (t : Text) (p : Frame) (r i : Nat) :=
  let w := fetch t i
  (decide (instruction t i = .ret) == (i == p.ret)) &&
    (i != p.ret || !parked p i) &&
    (i == p.entry || i + 1 == p.ret || !changes w 31) &&
    (next t i).all fun j =>
      region p.entry p.last j && j != p.entry && (j != p.ret || i+1 == p.ret) &&
      (j + 1 != p.ret || !parked p j) && move p r i j w

def checkFrame (t : Text) (r d : Nat) :=
  let p := frame r d
  p.entry == d && p.entry < p.ret && p.ret ≤ p.last && p.last < t.size &&
    !parked p p.entry && p.offset % 8 == 0 && p.offset + 8 ≤ p.size &&
    decide (decode (fetch t p.entry) = some (.immediate 0x20 31 31 (-(p.size : Int)))) &&
    decide (decode (fetch t (p.ret-1)) = some (.immediate 0x20 31 31 p.size)) &&
    (pcs p.entry p.last).all (row t p r)

variable {t : Text} {α : Type} {p : Frame} {i j r d : Nat} {a b v : α} {slot : Option α}

theorem listed {lo hi : Nat} (h : region lo hi i = true) : i ∈ pcs lo hi := by
  simp [region] at h
  simp [pcs,List.mem_range']
  rcases h with a | b
  · exact Or.inl ⟨i-lo,by omega,by omega⟩
  · exact Or.inr ⟨i-57,by omega,by omega⟩

/-- Project one activation onto its register and private slot. On a
    nested call no equality of register contents is required. -/
inductive Body (t : Text) (r : Nat) (p : Frame) (v : α) : Nat → α → Option α → Prop
  | enter : Body t r p v p.entry v none
  | step {i j a b slot cell} : Body t r p v i a slot → j ∈ next t i →
      (changes (fetch t i) r = false → b = a) →
      (save r p.offset (fetch t i) = true → cell = some a) →
      (clear p.offset (fetch t i) = true → cell = slot) →
      (reload r p.offset (fetch t i) = true → ∀ z, slot = some z → b = z) →
      Body t r p v j b cell

theorem stored (start : region p.entry p.last p.entry = true) (live : parked p p.entry = false)
    (rows : (pcs p.entry p.last).all (row t p r) = true)
    (path : Body t r p v i a slot) :
    region p.entry p.last i = true ∧ (if parked p i then slot = some v else a = v) := by
  induction path with
  | enter => simp [start,live]
  | @step i j x y before after _ edge keep put same read ih =>
    have ok := List.all_eq_true.mp rows i (listed ih.1)
    simp only [row,Bool.and_eq_true] at ok
    have step := List.all_eq_true.mp ok.2 j edge
    simp only [Bool.and_eq_true,move] at step
    refine ⟨step.1.1.1.1,?_⟩
    have prev := ih.2
    have valid := step.2
    cases src : parked p i <;> cases dst : parked p j <;> simp [src,dst] at prev valid ⊢
    · exact (keep valid).trans prev
    · exact (put valid).trans (congrArg some prev)
    · exact read valid v prev
    · exact (same valid).trans prev

def Returns (t : Text) (r d : Nat) (a b : α) :=
  ∃ i slot, Body t r (frame r d) a i b slot ∧ instruction t i = .ret

theorem restored (ok : checkFrame t r d = true) (path : Returns t r d a b) : b = a := by
  obtain ⟨i,cell,walk,done⟩ := path
  simp only [checkFrame,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,first⟩,last⟩,_⟩,live⟩,_⟩,_⟩,_⟩,_⟩,rows⟩ := ok
  have result := stored (by simp [region,show (frame r d).entry ≤ (frame r d).last by omega])
      live rows walk
  have h := List.all_eq_true.mp rows i (listed result.1)
  simp only [row,Bool.and_eq_true] at h
  have endPC : i = (frame r d).ret := by simpa [done] using h.1.1.1
  have ready : parked (frame r d) i = false := by simpa [endPC] using h.1.1.2
  simpa [ready] using result.2

structure Method where
  name : String
  entry : Nat
  last : Nat
  capture : Nat
  reg : Nat
  limit : Nat

def redeem : Method := ⟨"burn_and_redeem",234,615,250,23,391⟩
def deposit : Method := ⟨"deposit_and_mint",838,1241,855,8,1044⟩
def active (m : Method) (i : Nat) := m.capture+1 < i && i ≤ m.limit
def copy (r w : Nat) := decide (decode w = some (.immediate 0x20 r 10 0))

def kept (t : Text) (r i : Nat) :=
  match instruction t i with
  | .call dest => checkFrame t r dest
  | _ => !changes (fetch t i) r

def edge (t : Text) (m : Method) (i j : Nat) :=
  region m.entry m.last j &&
    (j != m.capture+1 || fetch t i == 0x600000a4) &&
    (!active m j || ((i == m.capture+1 && copy m.reg (fetch t i)) ||
                     (active m i && kept t m.reg i)))

def calls (m : Method) : List (Nat × Nat) :=
  if m.entry = 234 then [(257,63),(264,2651)] else [(862,63),(881,136),(889,1964)]

def checkMethod (t : Text) (m : Method) :=
  m.entry ≤ m.capture && m.capture + 1 < m.limit && m.limit ≤ m.last && m.last < t.size &&
    fetch t m.capture == 0x600000a4 && copy m.reg (fetch t (m.capture+1)) &&
    ((calls m).all fun pair => decide (instruction t pair.1 = .call pair.2)) &&
    (pcs m.entry m.last).all fun i => (next t i).all (edge t m i)

/-- Caller register and r10, starting with unrestricted values. The
    private execution is in this same text at the decoded destination. -/
inductive Run (t : Text) (m : Method) (v : α) : Nat → α → α → Prop
  | start {a x} : Run t m v m.entry a x
  | step {i j a x b y} : Run t m v i a x → j ∈ next t i →
      (fetch t i = 0x600000a4 → y = v) →
      (copy m.reg (fetch t i) = true → b = x) →
      (changes (fetch t i) m.reg = false → b = a) →
      (∀ d, instruction t i = .call d → Returns t m.reg d a b) →
      Run t m v j b y

theorem unchanged (checked : kept t r i = true)
    (same : changes (fetch t i) r = false → b = a)
    (child : ∀ d, instruction t i = .call d → Returns t r d a b) : b = a := by
  unfold kept at checked
  split at checked
  · rename_i dest h
    exact restored checked (child dest h)
  · exact same (by simpa using checked)

variable {m : Method} {x : α}

theorem carry (ok : checkMethod t m = true) (path : Run t m v i a x) :
    region m.entry m.last i = true ∧ (i = m.capture+1 → x = v) ∧
      (active m i = true → a = v) := by
  simp only [checkMethod,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨low,mid⟩,high⟩,_⟩,_⟩,_⟩,_⟩,rows⟩ := ok
  induction path with
  | start =>
    simp [region,show m.entry ≤ m.last by omega,active]
    all_goals omega
  | @step i j u z w y _ dest auth assign same child ih =>
    have hit := List.all_eq_true.mp (List.all_eq_true.mp rows i (listed ih.1)) j dest
    simp only [edge,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
      bne_iff_ne] at hit
    refine ⟨hit.1.1,fun eq => auth (hit.1.2.resolve_left (fun h => h eq)),?_⟩
    intro use
    rcases hit.2.resolve_left (by simp [use]) with h | h
    · exact (assign h.2).trans (ih.2.1 h.1)
    · exact (unchanged h.2 same child).trans (ih.2.2 h.1)

def sites (m : Method) := CodeC10Catalog.book.filter fun c =>
  c.owner == "n3x.n3x_hub" && c.method == m.name

def position (c : Card) := if c.method = redeem.name ∧ c.op = .transfer then 1 else 0

def aligned (m : Method) :=
  (sites m).all fun c =>
    active m (CodeC10Origin.start c) && decide (c.op ≠ .register ∧
      c.args[position c]? = some ("user",CodeCatalog.Place.reg m.reg) ∧
      (CodeOrigin.input c)[position c]? = some (.reg m.reg))

theorem census :
    (sites redeem).map CodeC10Origin.start = [291,315,353,391] ∧
    (sites deposit).map CodeC10Origin.start = [934,972,1010,1044] ∧
    aligned redeem = true ∧ aligned deposit = true := by
  decide +kernel

def check (file : Loaded) :=
  file.file.owner != "n3x.n3x_hub" || [redeem,deposit].all fun q =>
    file.directory.any (fun root => root.method == q.name && root.address == q.entry*4) &&
    checkMethod (text file.file) q

def All (files : List Loaded) :=
  ∀ file ∈ files, file.file.owner = "n3x.n3x_hub" → ∀ q ∈ [redeem,deposit],
    (∃ root ∈ file.directory, root.method = q.name ∧ root.address = q.entry*4) ∧
    (∀ pair ∈ calls q, instruction (text file.file) pair.1 = .call pair.2) ∧
    ∀ c ∈ sites q, c.op ≠ .register ∧
      c.args[position c]? = some ("user",CodeCatalog.Place.reg q.reg) ∧
      (CodeOrigin.input c)[position c]? = some (.reg q.reg) ∧
      ∀ {β : Type} {user arg tmp : β},
      Run (text file.file) q user (CodeC10Origin.start c) arg tmp → arg = user

theorem verified {files : List Loaded} (ok : files.all check = true) : All files := by
  intro file mem owner q planned
  have proofs := List.all_eq_true.mp ok file mem
  simp only [check,owner,bne_self_eq_false,Bool.false_or,List.all_eq_true] at proofs
  have both := proofs q planned
  rw [Bool.and_eq_true] at both
  obtain ⟨root,method⟩ := both
  refine ⟨by simpa [List.any_eq_true] using root,?_,?_⟩
  · simp only [checkMethod,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at method
    exact method.1.2
  have valid : aligned q = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at planned
    rcases planned with rfl | rfl
    · exact census.2.2.1
    · exact census.2.2.2
  intro card found
  have both := List.all_eq_true.mp valid card found
  rw [Bool.and_eq_true] at both
  obtain ⟨live,user⟩ := both
  obtain ⟨op,arg,input⟩ := of_decide_eq_true user
  exact ⟨op,arg,input, fun path => (carry method path).2.2 live⟩

/-- The user argument published and passed to the host is the authority.
    No equality of the before/after registers is assumed at either call. -/
theorem delivered {files : List Loaded} (ok : All files) (writes : CodeC10Entry.Verified files)
    {file : Loaded} (mem : file ∈ files) (owner : file.file.owner = "n3x.n3x_hub")
    (plan : m ∈ [redeem,deposit]) {c : Card} (site : c ∈ sites m)
    {β : Type} {alg : CodeSelection.Algebra α} {host : CodePublish.Primitives α} {view : α → β}
    (ran : Run (text file.file) m alg.authority (CodeC10Origin.start c) (alg.reg m.reg) x)
    (keep : CodeDelivery.Preserves c alg host view) :
    ∃ packet, CodeC10Visible.observe file.file c alg host view = some (packet,packet) ∧
      packet[position c]? = some (view alg.authority) := by
  obtain ⟨op,_,input,auth⟩ := (ok file mem owner m plan).2.2 c site
  obtain ⟨base,named⟩ := List.mem_filter.mp site
  rw [Bool.and_eq_true] at named
  have id : c.owner = file.file.owner :=
    (beq_iff_eq.mp named.1).trans owner.symm
  obtain ⟨_,entry⟩ := CodeC10Entry.find writes.checked mem
  obtain ⟨selection,publish,_⟩ := entry.operands c (CodeC10Entry.member.mpr ⟨base,id⟩)
  obtain ⟨r,t,setup,_,run,log,del⟩ := CodeC10Origin.delivered selection publish alg host
  have standard : CodeC10Publish.original (CodePolicy.number c.op) host r =
      CodePublish.inputs (CodePolicy.number c.op) r := by
    cases eq : c.op <;> first | rfl | contradiction
  have eq := del.preserves β view (by rw [log]; exact keep)
  rw [standard,← del.order,log] at eq
  refine ⟨(CodeDelivery.values c alg).map view,?_,?_⟩
  · simp only [CodeC10Visible.observe,setup,run,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,log,eq,CodeDelivery.values]
  · simp only [CodeDelivery.values,List.getElem?_map,input,Option.map_some,CodeSelection.eval,
      auth ran]

end SoraSwap.CodeC10Authority
