import SoraSwap.Privacy

/-!
OpenSSL input handling in scripts/iroha_canonical_request_auth.py.
Assume stable, distinct open descriptors, faithful POSIX metadata and offsets,
an effective UID fixed for the operation and writes consuming the reported
prefix. TemporaryFile and ExitStack register and close inputs as modeled.
The checks are snapshots. Kernel or process compromise, descriptor theft,
memory erasure, child behavior, failed close calls and changes between a
check and use are not covered.
-/
namespace SoraSwap.SigningFiles
open Privacy.Source

structure Sample where
  inheritable : Bool
  regular : Bool
  mode : Nat
  owner : Nat
  links : Nat
  size : Nat

def allowed (user fd offset : Nat) (s : Sample) :=
  denySigningInput fd s.inheritable s.regular s.mode s.owner user s.links s.size offset = false

def anonymous (user fd offset : Nat) (s : Sample) :=
  2 < fd ∧ s.inheritable = false ∧ s.regular = true ∧ s.mode = 384 ∧
    s.owner = user ∧ s.links = 0 ∧ s.size = offset

theorem descriptor_guard (user fd offset : Nat) (s : Sample) :
    allowed user fd offset s ↔ anonymous user fd offset s := by
  simp [allowed, denySigningInput, anonymous, and_assoc]

abbrev Bytes := List UInt8

structure Chunk where
  sample : Sample
  bytes : Bytes

/-- A failed attempt may stop at any offset. A successful rewind requires
    the final descriptor check after the entire input has been consumed. -/
inductive Writes (user fd : Nat) : Nat → Bytes → List Chunk → Option Sample → Prop
  | stopped (offset remaining) : Writes user fd offset remaining [] none
  | ready {offset final} (check : allowed user fd offset final) :
      Writes user fd offset [] [] (some final)
  | write {offset n : Nat} {view : Bytes} {s : Sample} {events : List Chunk} {out : Option Sample}
      (check : allowed user fd offset s) (progress : 0 < n) (fits : n ≤ view.length)
      (more : Writes user fd (offset + n) (view.drop n) events out) :
      Writes user fd offset view (⟨s, view.take n⟩ :: events) out

/-- Even on failure, the bytes written form a checked prefix. Each write,
    including a retry, starts at the number of previously consumed bytes. -/
theorem checked_prefix {user fd offset : Nat} {view : Bytes} {events : List Chunk}
    {out : Option Sample} (h : Writes user fd offset view events out) :
    (∃ rest, events.flatMap Chunk.bytes ++ rest = view) ∧
    (∀ final, out = some final →
      events.flatMap Chunk.bytes = view ∧ anonymous user fd (offset + view.length) final) ∧
    ∀ prior c suffix, events = prior ++ c :: suffix →
      anonymous user fd (offset + (prior.flatMap Chunk.bytes).length) c.sample ∧
      0 < c.bytes.length := by
  induction h with
  | stopped =>
    refine ⟨⟨_, rfl⟩, by simp, ?_⟩
    intro prior c suffix
    cases prior <;> simp
  | ready check =>
    refine ⟨⟨[], rfl⟩, ?_, ?_⟩
    · intro final eq
      cases eq
      exact ⟨rfl, (descriptor_guard ..).mp check⟩
    · intro prior c suffix
      cases prior <;> simp
  | @write offset n view s events out check progress fits more ih =>
    obtain ⟨⟨rest, prefixEq⟩, complete, safe⟩ := ih
    refine ⟨⟨rest, by simp [prefixEq]⟩, ?_, ?_⟩
    · intro final eq
      obtain ⟨all, last⟩ := complete final eq
      refine ⟨by simp [all], ?_⟩
      rw [List.length_drop, Nat.add_assoc, Nat.add_sub_of_le fits] at last
      exact last
    · intro prior c suffix eq
      cases prior with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        exact ⟨(descriptor_guard ..).mp check, by simpa [Nat.min_eq_left fits] using progress⟩
      | cons first prior =>
        obtain ⟨rfl, later⟩ := List.cons.inj eq
        simpa [Nat.min_eq_left fits, Nat.add_assoc] using safe prior c suffix later

/-- The acquisition stage for one input, with the write evidence for every
    file that entered the context. Remaining attempts after failure are inert. -/
inductive Attempt (user : Nat) where
  | unavailable
  | opened (fd : Nat) (payload : Bytes) (events : List Chunk) (out : Option Sample)
      (writes : Writes user fd 0 payload events out)

structure Trace where
  acquired : List Nat
  passed : Option (List Nat)
  closed : List Nat

variable {user : Nat}

/-- Once an input has entered the stack it is scheduled for cleanup even
    when it fails before the list comprehension can return. The same stack
    unwinds on normal return and on exceptions from the child invocation. -/
def stage : List (Attempt user) → Trace
  | [] => ⟨[], some [], []⟩
  | .unavailable :: _ => ⟨[], none, []⟩
  | .opened fd _ _ none _ :: _ => ⟨[fd], none, [fd]⟩
  | .opened fd _ _ (some _) _ :: rest =>
    let t := stage rest
    ⟨fd :: t.acquired, t.passed.map (fd :: ·), t.closed ++ [fd]⟩

theorem cleanup (inputs : List (Attempt user)) :
    (stage inputs).closed = (stage inputs).acquired.reverse := by
  induction inputs with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | unavailable => rfl
    | opened fd data events out evidence =>
      cases out <;> simp [stage, ih]

/-- Only fully prepared inputs can be handed to the child, in exactly
    acquisition order. A failed prefix cannot result in a partial handoff. -/
theorem handoff (inputs : List (Attempt user)) {fds : List Nat}
    (sent : (stage inputs).passed = some fds) :
    fds = (stage inputs).acquired ∧ fds.length = inputs.length ∧
    ∀ a ∈ inputs, ∃ fd data events final h,
      a = Attempt.opened fd data events (some final) h ∧ fd ∈ fds ∧
      events.flatMap Chunk.bytes = data ∧ anonymous user fd data.length final := by
  induction inputs generalizing fds with
  | nil => simp [stage] at sent; simp [sent, stage]
  | cons a rest ih =>
    cases a with
    | unavailable => simp [stage] at sent
    | opened fd data events out evidence =>
      cases out with
      | none => simp [stage] at sent
      | some final =>
        obtain ⟨tail, ready, rfl⟩ := Option.map_eq_some_iff.mp sent
        obtain ⟨eq, len, all⟩ := ih ready
        refine ⟨by simp [stage, eq], by simp [len], ?_⟩
        intro x mem
        rcases List.mem_cons.mp mem with rfl | later
        · obtain ⟨bytes, privateFd⟩ := (checked_prefix evidence).2.1 final rfl
          exact ⟨fd, data, events, final, evidence, rfl, by simp, bytes, by simpa using privateFd⟩
        · obtain ⟨f, bytes, history, s, h, hx, member, ok⟩ := all x later
          exact ⟨f, bytes, history, s, h, hx, List.mem_cons_of_mem _ member, ok⟩

end SoraSwap.SigningFiles
