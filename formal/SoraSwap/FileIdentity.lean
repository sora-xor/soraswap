import SoraSwap.Privacy

/-!
Successful file reads in secure_client_config.py and serve_contract_console.py.
scripts/check_file_identity.py checks the corresponding Python AST fragments.
The three observations are a non-following path stat, fstat after open and
fstat after reading from the same descriptor. The last is *not* a path stat.
Assume standard POSIX mode bits, faithful stat values, a stable effective UID,
trusted Python primitives, and a descriptor that stays bound to its opened
object. Neither later path identity nor uniqueness after inode reuse follows.
Path resolution, repository containment, Git status, ACLs, file cleanup,
blocking on special files, TOML parsing and subsequent key use are out of scope.
-/
namespace SoraSwap.FileIdentity

open Privacy.Source

/-- Exact tuple in identity and _file_identity. mode is S_IMODE, kind is S_IFMT.
    Timestamps can precede the Unix epoch. -/
structure Stamp where
  dev : Nat
  ino : Nat
  uid : Nat
  gid : Nat
  kind : Nat
  mode : Nat
  nlink : Nat
  size : Nat
  mtimeNs : Int
  ctimeNs : Int
  deriving DecidableEq

inductive Reader where
  | config | signer | token

def restricted (r : Reader) (production : Bool) : Bool :=
  match r with
  | .config | .signer => production
  | .token => true

def maximum : Reader → Nat
  | .config | .signer => 1048576
  | .token => 65536

/-- The console checks the initial file type and then compares the entire
    tuple. The CLI also explicitly tests the opened descriptor's file type. -/
def mayRead (r : Reader) (prod : Bool) (user : Nat) (before opened : Stamp) : Prop :=
  ¬ (before.kind = 40960 ∨ before.kind ≠ 32768) ∧
  (match r with
   | .signer => ¬ (before ≠ opened)
   | .config | .token => ¬ (opened.kind ≠ 32768 ∨ before ≠ opened)) ∧
  (match r with
   | .config => denyConfig prod opened.mode opened.nlink opened.uid user
   | .signer => denySigner prod opened.mode opened.nlink opened.uid user
   | .token => denyToken opened.mode opened.nlink opened.uid user) = false

def accepted (r : Reader) (prod : Bool) (user : Nat)
    (before opened after : Stamp) (length : Nat) : Prop :=
  mayRead r prod user before opened ∧ ¬ length > maximum r ∧ ¬ opened ≠ after

def privateFile (s : Stamp) (user : Nat) : Prop :=
  s.mode = 384 ∧ s.nlink = 1 ∧ s.uid = user

/-- The checks before any secret bytes are read, including unconditional
    token protection. No promise of 0600 on nonproduction config files. -/
theorem read_guard (r : Reader) (prod : Bool) (user : Nat) (a b : Stamp) :
    mayRead r prod user a b ↔
      a = b ∧ b.kind = 32768 ∧ (restricted r prod = true → privateFile b user) := by
  cases r <;> cases prod <;>
    simp [mayRead, restricted, privateFile, denySigner, denyConfig, denyToken] <;> grind

/-- Characterizes the selected gates only. Additional checks may still fail. -/
theorem sampled_identity (r : Reader) (prod : Bool) (user : Nat)
    (a b c : Stamp) (length : Nat) :
    accepted r prod user a b c length ↔
      a = b ∧ b = c ∧ c.kind = 32768 ∧
      (restricted r prod = true → privateFile c user) ∧ length ≤ maximum r := by
  simp only [accepted, read_guard]
  grind

/-- The bytes below are mathematical observations, not values available to
    the program from a stat call. The proof does not equate st_size to a read
    count. For example, the bound in the code tests len(raw). -/
structure File where
  stamp : Stamp
  bytes : List UInt8

/-- Successful sequential chunks starting at an offset. Each chunk may see
    different data. A completed, bounded read sees EOF, since both paths
    request one byte more than the limit. Assume ordinary regular-file reads,
    no seek or concurrent use of the descriptor and faithful EOF reporting. -/
inductive Reads : Nat → List File → List UInt8 → Prop
  | eof (offset : Nat) (f : File) (ended : f.bytes.drop offset = []) :
    Reads offset [f] []
  | chunk (offset count : Nat) (f : File) {rest : List File} {tail : List UInt8}
      (fits : 0 < count ∧ count ≤ (f.bytes.drop offset).length)
      (more : Reads (offset + count) rest tail) :
    Reads offset (f :: rest) ((f.bytes.drop offset).take count ++ tail)

theorem read_stable {offset : Nat} {samples : List File} {raw : List UInt8}
    (data : List UInt8) (read : Reads offset samples raw)
    (stable : ∀ f ∈ samples, f.bytes = data) : raw = data.drop offset := by
  induction read with
  | eof offset f ended =>
    rw [← stable f (by simp)]
    exact ended.symm
  | chunk offset count f fits more ih =>
    rw [stable f (by simp), ih (fun g hg => stable g (List.mem_cons_of_mem _ hg)),
      ← List.drop_drop, List.take_append_drop]

/-- Additional filesystem assumption. The change clock cannot move backwards
    and distinct contents at consecutive observations must advance it strictly.
    This is *not* implied by POSIX stat or the ns representation. The assumption
    includes the path-to-descriptor handoff and rules out timestamp collisions
    for differing data. No claim about changes between observations. -/
def visibleChanges (a b : File) : Prop :=
  a.stamp.ctimeNs ≤ b.stamp.ctimeNs ∧
  (a.bytes ≠ b.bytes → a.stamp.ctimeNs < b.stamp.ctimeNs)

inductive History : File → List File → File → Prop
  | last {a b : File} (step : visibleChanges a b) : History a [] b
  | next {a b c : File} {fs : List File} (step : visibleChanges a b)
      (tail : History b fs c) : History a (b :: fs) c

theorem monotone {a c : File} {fs : List File} (h : History a fs c) :
    a.stamp.ctimeNs ≤ c.stamp.ctimeNs := by
  induction h with
  | last step => exact step.1
  | next step tail ih => exact Int.le_trans step.1 ih

theorem all_stable {a c : File} {fs : List File} (h : History a fs c)
    (equal : a.stamp.ctimeNs = c.stamp.ctimeNs) :
    ∀ f ∈ fs, f.bytes = a.bytes := by
  induction h with
  | last => simp
  | @next a b c fs step tail ih =>
    have le := monotone tail
    have lo := step.1
    have unchanged : a.bytes = b.bytes := by
      apply Classical.byContradiction
      intro diff
      have lt := step.2 diff
      omega
    intro f mem
    rw [unchanged]
    rcases List.mem_cons.mp mem with same | later
    · exact congrArg File.bytes same
    · exact ih (by omega) _ later

/-- Under the explicit history and descriptor assumptions, even a sequence
    of partial reads returns precisely the pre-open bytes. -/
theorem coherent_read {r : Reader} {prod : Bool} {user : Nat} {a b c : File}
    {samples : List File} {raw : List UInt8}
    (ok : accepted r prod user a.stamp b.stamp c.stamp raw.length)
    (evolution : History a (b :: samples) c) (read : Reads 0 samples raw) :
    raw = a.bytes := by
  obtain ⟨ab, bc, _⟩ := (sampled_identity ..).mp ok
  have stable := all_stable evolution (congrArg Stamp.ctimeNs (ab.trans bc))
  exact read_stable a.bytes read (fun f mem => stable f (List.mem_cons_of_mem _ mem))

/-- A counterexample to unconditional byte integrity from metadata alone.
    A one-byte edit followed by restoration can pass all modeled token gates
    if the observations share metadata. This is a model witness only. -/
theorem same_stamp_is_insufficient :
    ∃ a b : File, a.stamp = b.stamp ∧
      accepted .token false 7 a.stamp a.stamp a.stamp b.bytes.length ∧
      Reads 0 [b, b] b.bytes ∧ b.bytes ≠ a.bytes := by
  let s : Stamp := ⟨1, 1, 7, 7, 32768, 384, 1, 1, 0, 0⟩
  let a : File := ⟨s, [65]⟩
  let b : File := ⟨s, [66]⟩
  refine ⟨a, b, rfl, (sampled_identity ..).mpr ?_, ?_, ?_⟩
  · simp [a, b, s, restricted, maximum, privateFile]
  · exact Reads.chunk 0 1 b (by simp [b]) (Reads.eof 1 b rfl)
  · simp [a, b]

end SoraSwap.FileIdentity
