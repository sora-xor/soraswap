import SoraSwap.ClientOutput

/-!
Cleanup of generated private files in scripts/secure_client_config.py.
The source gate checks the suffix syntax, stat fields, descriptor-relative
calls, both passes, and the order of destructive calls. A Sample contains
the result of parsing the path's suffix and three metadata observations.
Unused observations after an early exit are arbitrary.

Assume faithful suffix parsing, stable effective uid, ordinary POSIX file
kinds, non-following path stats, descriptor identity and directory listings.
The events are *authorized calls*. An I/O error can truncate execution.
There is no exclusion of path changes between the final sample and unlink
or rmdir, no defense against inode reuse, and no secure erasure claim.
A suffix is an identifier, not proof that this process created the file.
-/
namespace SoraSwap.ClientCleanup

open FileIdentity

namespace Projection

structure Sample where
  name : String
  suffix : Option (Nat × Nat)
  before : Stamp
  opened : Stamp
  after : Stamp

def file (user : Nat) (s : Sample) : Bool :=
  decide (s.suffix = some (s.opened.dev, s.opened.ino) ∧ s.opened.kind = 32768 ∧
    s.opened.mode = 384 ∧ s.opened.nlink = 1 ∧ s.opened.uid = user ∧ s.before = s.opened)

def single (user : Nat) (s : Sample) : Bool :=
  file user s && decide (s.opened = s.after)

def directory (user : Nat) (s : Sample) : Bool :=
  decide (s.suffix = some (s.opened.dev, s.opened.ino) ∧ s.opened.kind = 16384 ∧
    s.opened.mode = 448 ∧ s.opened.uid = user ∧ s.before = s.opened)

def recheck (user : Nat) (s : Sample) : Bool :=
  decide (s.suffix = some (s.after.dev, s.after.ino) ∧ s.after.kind = 32768 ∧
    s.after.mode = 384 ∧ s.after.nlink = 1 ∧ s.after.uid = user)

def stable (s : Sample) : Bool :=
  decide ((s.opened.dev, s.opened.ino, s.opened.uid, s.opened.gid, s.opened.kind, s.opened.mode) =
          (s.after.dev, s.after.ino, s.after.uid, s.after.gid, s.after.kind, s.after.mode))

structure Plan where
  unlinks : List Sample
  rmdir : Bool

def cleanup (user : Nat) (d : Sample) (entries : List Sample) : Plan :=
  if directory user d && entries.all (file user) then
    ⟨entries.takeWhile (recheck user), entries.all (recheck user) && stable d⟩
  else ⟨[], false⟩

end Projection

open Projection

def boundFile (user : Nat) (s : Sample) (m : Stamp) : Prop :=
  s.suffix = some (m.dev, m.ino) ∧ m.kind = 32768 ∧ privateFile m user

def checkedFile (user : Nat) (s : Sample) : Prop :=
  s.before = s.opened ∧ boundFile user s s.opened

def checkedDirectory (user : Nat) (d : Sample) : Prop :=
  d.before = d.opened ∧ d.suffix = some (d.opened.dev, d.opened.ino) ∧
  d.opened.kind = 16384 ∧ d.opened.mode = 448 ∧ d.opened.uid = user

variable {u : Nat} {s d : Sample} {es : List Sample}

theorem file_iff : file u s = true ↔ checkedFile u s := by
  simp only [file, decide_eq_true_eq, checkedFile, boundFile, privateFile]
  grind

theorem directory_iff : directory u d = true ↔ checkedDirectory u d := by
  simp only [directory, decide_eq_true_eq, checkedDirectory]
  grind

theorem recheck_iff : recheck u s = true ↔ boundFile u s s.after := by
  simp only [recheck, decide_eq_true_eq, boundFile, privateFile]

theorem single_iff : single u s = true ↔
    s.before = s.opened ∧ s.opened = s.after ∧ boundFile u s s.after := by
  simp only [single, Bool.and_eq_true, file_iff, checkedFile, decide_eq_true_eq]
  grind

/-- Compose the final output guard with the one-file cleanup check when
    the generated path and its metadata are unchanged at cleanup. -/
theorem published_file {n : Nat} {initial fd path : Stamp} (name : String)
    (checked : ClientOutput.outputCheck u n initial fd path) :
    single u ⟨name, some (initial.dev, initial.ino), path, path, path⟩ = true := by
  obtain ⟨_, hdev, hino, reg, _, privatePath⟩ := ClientOutput.checked_path _ _ _ _ _ checked
  exact single_iff.mpr ⟨rfl, rfl, by simp [hdev, hino], reg, privatePath⟩

def preflight (u : Nat) (d : Sample) (es : List Sample) : Prop :=
  checkedDirectory u d ∧ ∀ e ∈ es, checkedFile u e

theorem preflight_iff : (directory u d && es.all (file u)) = true ↔ preflight u d es := by
  simp only [Bool.and_eq_true, directory_iff, List.all_eq_true, file_iff, preflight]

/-- One bad descriptor observation anywhere prevents every destructive call. -/
theorem preflight_failure (bad : ¬preflight u d es) : cleanup u d es = ⟨[], false⟩ := by
  unfold cleanup
  rw [ite_eq_right (mt preflight_iff.mp bad)]

private theorem checked_prefix {α : Type} (p : α → Bool) (xs : List α) :
    ∀ x ∈ xs.takeWhile p, p x = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [List.takeWhile, h] <;> grind

private theorem complete_prefix {α : Type} {p : α → Bool} {xs : List α}
    (ok : ∀ x ∈ xs, p x = true) : xs.takeWhile p = xs := by
  simpa using List.takeWhile_append_of_pos (l₂ := []) ok

/-- Even with an I/O failure, each attempted unlink is drawn in order
    from the directory enumeration. -/
theorem in_order {calls : List Sample} (h : calls <+: (cleanup u d es).unlinks) :
    calls <+: es := by
  apply h.trans
  unfold cleanup
  split
  · exact List.takeWhile_prefix _
  · exact List.nil_prefix

theorem no_repeated_name {calls : List Sample} (h : calls <+: (cleanup u d es).unlinks)
    (distinct : (es.map Sample.name).Nodup) : (calls.map Sample.name).Nodup :=
  ((in_order h).map _).sublist.nodup distinct

/-- Every attempted unlink has passed full preflight, and the latest path
    sample has the original device and inode and is still a private regular
    file owned by the effective user. The second pass permits changes to
    group, size and timestamps. -/
theorem unlink_authorized {calls : List Sample} (h : calls <+: (cleanup u d es).unlinks)
    (event : s ∈ calls) :
    preflight u d es ∧ checkedFile u s ∧ s.after.dev = s.opened.dev ∧
    s.after.ino = s.opened.ino ∧ boundFile u s s.after := by
  have seen := (in_order h).mem event
  have attempted := h.mem event
  unfold cleanup at attempted
  split at attempted
  · rename_i ok
    have ready := preflight_iff.mp ok
    have initial := ready.2 s seen
    have final := recheck_iff.mp (checked_prefix _ _ s attempted)
    have equal := Option.some.inj (final.1.symm.trans initial.2.1)
    exact ⟨ready, initial, (Prod.mk.inj equal).1, (Prod.mk.inj equal).2, final⟩
  · simp at attempted

/-- For a caller reusing a generated suffix, either cleanup path checks the
    published device, inode, owner, file kind, permissions and link count.
    This allows a caller to write temporary data between creation and cleanup. -/
theorem publication_preserved {n : Nat} {initial fd path : Stamp}
    (checked : ClientOutput.outputCheck u n initial fd path)
    (generated : s.suffix = some (initial.dev, initial.ino))
    (authorized : single u s = true ∨ s ∈ (cleanup u d es).unlinks) :
    s.after.dev = path.dev ∧ s.after.ino = path.ino ∧ s.after.uid = path.uid ∧
    s.after.kind = path.kind ∧ s.after.mode = path.mode ∧ s.after.nlink = path.nlink := by
  have safe : boundFile u s s.after := by
    rcases authorized with one | many
    · exact (single_iff.mp one).2.2
    · exact (unlink_authorized List.prefix_rfl many).2.2.2.2
  obtain ⟨_, _, _, _, privatePath⟩ := ClientOutput.checked_path _ _ _ _ _ checked
  unfold boundFile privateFile at safe
  unfold privateFile at privatePath
  grind

/-- A late failure cannot undo earlier calls, and no later entry is tried. -/
theorem first_recheck_failure {prior later : List Sample}
    (ok : preflight u d (prior ++ s :: later))
    (good : ∀ e ∈ prior, boundFile u e e.after) (bad : ¬boundFile u s s.after) :
    cleanup u d (prior ++ s :: later) = ⟨prior, false⟩ := by
  have earlier : ∀ e ∈ prior, recheck u e = true := fun e m => recheck_iff.mpr (good e m)
  have rejected := mt recheck_iff.mp bad
  unfold cleanup
  rw [ite_eq_left (preflight_iff.mpr ok), List.takeWhile_append_of_pos earlier,
    List.takeWhile_cons_of_neg rejected]
  simp [rejected]

def sameDirectory (d : Sample) : Prop :=
  d.after.dev = d.opened.dev ∧ d.after.ino = d.opened.ino ∧
  d.after.uid = d.opened.uid ∧ d.after.gid = d.opened.gid ∧
  d.after.kind = d.opened.kind ∧ d.after.mode = d.opened.mode

/-- Directory metadata such as size and timestamps may reflect child
    removal. All six security-relevant fields must still coincide. -/
theorem rmdir_iff : (cleanup u d es).rmdir = true ↔
    preflight u d es ∧ (∀ e ∈ es, boundFile u e e.after) ∧ sameDirectory d := by
  unfold cleanup
  split
  · rename_i ok
    simp only [Bool.and_eq_true, List.all_eq_true, recheck_iff, stable, decide_eq_true_eq,
      Prod.mk.injEq, sameDirectory, preflight_iff.mp ok, true_and]
    grind
  · rename_i bad
    simp [mt preflight_iff.mpr bad]

theorem rmdir_after_all (done : (cleanup u d es).rmdir = true) :
    (cleanup u d es).unlinks = es ∧ d.suffix = some (d.after.dev, d.after.ino) ∧
    d.after.kind = 16384 ∧ d.after.mode = 448 ∧ d.after.uid = u := by
  obtain ⟨ready, pass, unchanged⟩ := rmdir_iff.mp done
  refine ⟨?_, ?_⟩
  · unfold cleanup
    rw [ite_eq_left (preflight_iff.mpr ready)]
    exact complete_prefix (fun e m => recheck_iff.mpr (pass e m))
  · have dir := ready.1
    unfold checkedDirectory at dir
    unfold sameDirectory at unchanged
    grind

end SoraSwap.ClientCleanup
