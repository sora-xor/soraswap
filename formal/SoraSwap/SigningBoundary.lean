import SoraSwap.FileIdentity
import SoraSwap.SigningFiles
import SoraSwap.Protocol

/-!
Key provenance and observable Ed25519 staging traces. The model starts with
a successful parse of the selected signer's canonical private multihash,
whose 64 hex digits decode to 32 bytes. The DER wrapper is copied from
sign_ed25519_message. The argument order, write loop, descriptor predicate
and command are covered by check_privacy.py.

We compare sets of possible traces, including partial failures. This assumes
that equal-length buffers admit the same syscall outcomes, with stable,
distinct descriptors and faithful writes as in SigningFiles. An observer
gets descriptor metadata and write sizes but cannot inspect the buffers,
file contents, process memory, child results, error text or timing.
-/
namespace SoraSwap.SigningBoundary
open SigningFiles Privacy.Source

abbrev Seed := { bytes : Bytes // bytes.length = 32 }

def der (seed : Seed) : Bytes :=
  [0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70,
   0x04, 0x22, 0x04, 0x20] ++ seed.val

theorem der_length (seed : Seed) : (der seed).length = 48 := by
  simp [der, seed.property]

def metadata (chunk : Chunk) : Sample × Nat := (chunk.sample, chunk.bytes.length)

variable {user : Nat}

/-- Reconstruct a write witness with the very same short writes, checks
    and final outcome, even if the original trace stopped partway through. -/
theorem replay_writes {fd offset : Nat} {original : Bytes} {events : List Chunk}
    {out : Option Sample} (writes : Writes user fd offset original events out)
    (replacement : Bytes) (size : original.length = replacement.length) :
    ∃ other, Writes user fd offset replacement other out ∧
      other.map metadata = events.map metadata := by
  induction writes generalizing replacement with
  | stopped => exact ⟨[], .stopped .., rfl⟩
  | ready checked =>
    cases replacement with
    | nil => exact ⟨[], .ready checked, rfl⟩
    | cons => simp at size
  | @write offset n view sample tail out checked progress fits more ih =>
    obtain ⟨other, writes, metadataEq⟩ :=
      ih (replacement.drop n) (by simp only [List.length_drop, size])
    exact ⟨_, .write checked progress (size ▸ fits) writes,
      by simp only [List.map_cons, metadataEq, metadata, List.length_take, size]⟩

/-- The second attempt, even if supplied, is inert when the first fails. -/
def input (payload : Bytes) : Attempt user → Prop
  | .unavailable => True
  | .opened _ actual _ _ _ => actual = payload

abbrev FileLog := Option (Nat × List (Sample × Nat) × Option Sample)

def fileLog : Attempt user → FileLog
  | .unavailable => none
  | .opened fd _ events out _ => some (fd, events.map metadata, out)

theorem replay_input {a : Attempt user} {original replacement : Bytes}
    (given : input original a) (size : original.length = replacement.length) :
    ∃ b : Attempt user, input replacement b ∧ fileLog b = fileLog a ∧
      ∀ rest, stage (b :: rest) = stage (a :: rest) := by
  cases a with
  | unavailable => exact ⟨.unavailable, trivial, rfl, fun _ => rfl⟩
  | opened fd payload events out writes =>
    change payload = original at given
    subst payload
    obtain ⟨other, h, same⟩ := replay_writes writes replacement size
    refine ⟨.opened fd replacement other out h, rfl, by simp only [fileLog, same], ?_⟩
    intro rest
    cases out <;> rfl

structure Observation where
  keyFile : FileLog
  messageFile : FileLog
  descriptors : Trace
  argv : Option (List String)

def command (tool : String) : Option (List Nat) → Option (List String)
  | some [keyFd, msgFd] => some (signingCommand tool keyFd msgFd)
  | _ => none

def observe (tool : String) (key msg : Attempt user) : Observation :=
  let t := stage [key, msg]
  ⟨fileLog key, if (stage [key]).passed.isSome then fileLog msg else none,
    t, command tool t.passed⟩

def Run (seed : Seed) (message : Bytes) (key msg : Attempt user) : Prop :=
  input (der seed) key ∧ input message msg ∧ (stage [key, msg]).acquired.Nodup

def possible (user : Nat) (tool : String) (seed : Seed) (message : Bytes)
    (view : Observation) : Prop :=
  ∃ key msg : Attempt user, Run seed message key msg ∧ observe tool key msg = view

theorem replay {tool : String} {a b : Seed} {m n : Bytes} {view : Observation}
    (size : m.length = n.length) (run : possible user tool a m view) :
    possible user tool b n view := by
  obtain ⟨key, msg, ⟨k, v, distinct⟩, rfl⟩ := run
  obtain ⟨key', k', klog, ks⟩ := replay_input k ((der_length a).trans (der_length b).symm)
  obtain ⟨msg', v', vlog, vs⟩ := replay_input v size
  have both : stage [key', msg'] = stage [key, msg] := by
    rw [ks]
    have tail := vs []
    cases key with
    | unavailable => rfl
    | opened fd payload events out h =>
      cases out <;> simp only [stage, tail]
  refine ⟨key', msg', ⟨k', v', by rwa [both]⟩, ?_⟩
  simp only [observe, klog, vlog, both, ks]

/-- Equality of the full sets of projected traces. A particular schedule,
    probability distribution or secret-dependent timing is not asserted. -/
theorem trace_equivalence (user : Nat) (tool : String) (a b : Seed)
    (m n : Bytes) (size : m.length = n.length) (view : Observation) :
    possible user tool a m view ↔ possible user tool b n view :=
  ⟨replay size, replay size.symm⟩

/-- No equal-length premise on the two transactions or their payloads.
    The extracted signing gates enforce the message sizes themselves. -/
theorem detached_equivalence {digest : Bytes → Bytes} (user : Nat) (tool : String)
    (a b : Seed) (e f : Protocol.Exchange digest) (view : Observation) :
    possible user tool a e.draft.signingMessage view ↔
      possible user tool b f.draft.signingMessage view := by
  have x := ((Privacy.reaches_signing digest e.draft).mp e.reached).2.1
  have y := ((Privacy.reaches_signing digest f.draft).mp f.reached).2.1
  exact trace_equivalence user tool a b _ _ (x.trans y.symm) view

def contents : Attempt user → Bytes
  | .unavailable => []
  | .opened _ _ events _ _ => events.flatMap Chunk.bytes

def fileSize : FileLog → Option Nat
  | some (_, _, some sample) => some sample.size
  | _ => none

/-- Recover the actual ordered buffers, through arbitrary short writes,
    and the sizes visible in a completed trace. -/
theorem complete {tool : String} {seed : Seed} {m : Bytes} {key msg : Attempt user}
    {fds : List Nat} (run : Run seed m key msg)
    (sent : (observe tool key msg).descriptors.passed = some fds) :
    contents key = der seed ∧ contents msg = m ∧
    fileSize (observe tool key msg).keyFile = some 48 ∧
    fileSize (observe tool key msg).messageFile = some m.length ∧
    ∃ k v, fds = [k, v] ∧ k ≠ v ∧ 2 < k ∧ 2 < v ∧
      (observe tool key msg).descriptors.closed = [v, k] ∧
      (observe tool key msg).argv = some (signingCommand tool k v) := by
  obtain ⟨hk, hm, distinct⟩ := run
  change (stage [key, msg]).passed = some fds at sent
  cases key with
  | unavailable => simp [stage] at sent
  | opened k bytes xs out writes =>
    change bytes = der seed at hk
    subst bytes
    cases out with
    | none => simp [stage] at sent
    | some last =>
      cases msg with
      | unavailable => simp [stage] at sent
      | opened v data ys endState more =>
        change data = m at hm
        subst data
        cases endState with
        | none => simp [stage] at sent
        | some final =>
          obtain ⟨keyBytes, keyOK⟩ := (checked_prefix writes).2.1 last rfl
          obtain ⟨msgBytes, msgOK⟩ := (checked_prefix more).2.1 final rfl
          have ks : last.size = 48 := by
            simpa only [Nat.zero_add, der_length] using keyOK.2.2.2.2.2.2
          have ms : final.size = m.length := by
            simpa only [Nat.zero_add] using msgOK.2.2.2.2.2.2
          simp [stage] at distinct sent
          exact ⟨keyBytes, msgBytes, congrArg some ks, congrArg some ms,
            k, v, sent.symm, distinct, keyOK.1, msgOK.1, rfl, rfl⟩

private def sample (user n : Nat) : Sample := ⟨false, true, 384, user, 0, n⟩

private theorem writable (user fd : Nat) (safe : 2 < fd) (m : Bytes) :
    ∃ events, Writes user fd 0 m events (some (sample user m.length)) := by
  have guard (n : Nat) : allowed user fd n (sample user n) :=
    (descriptor_guard ..).mpr ⟨safe, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases empty : m = []
  · subst m
    exact ⟨[], .ready (guard 0)⟩
  · have final : Writes user fd (0 + m.length) (m.drop m.length) []
        (some (sample user m.length)) := by
      rw [Nat.zero_add, List.drop_length]
      exact .ready (guard _)
    exact ⟨_, .write (guard 0) (List.length_pos_iff.mpr empty) (Nat.le_refl _) final⟩

/-- Nonvacuity of successful traces for every input pair in this model.
    This is a witness, not a promise that the OS will succeed. -/
theorem success_possible (user : Nat) (tool : String) (seed : Seed) (m : Bytes) :
    ∃ view, possible user tool seed m view ∧ view.descriptors.passed = some [3, 4] := by
  obtain ⟨xs, x⟩ := writable user 3 (by decide) (der seed)
  obtain ⟨ys, y⟩ := writable user 4 (by decide) m
  exact ⟨_, ⟨.opened 3 _ xs _ x, .opened 4 _ ys _ y, ⟨rfl, rfl, by simp [stage]⟩, rfl⟩, rfl⟩

/-- Exact leakage for this trace model. Comparing the sets of observable
    outcomes is equivalent to comparing the lengths of the signed bytes. -/
theorem traces_iff_length (user : Nat) (tool : String) (a b : Seed) (m n : Bytes) :
    (∀ view, possible user tool a m view ↔ possible user tool b n view) ↔
      m.length = n.length := by
  refine ⟨?_, fun size => trace_equivalence user tool a b m n size⟩
  intro same
  obtain ⟨view, left, sent⟩ := success_possible user tool a m
  obtain ⟨k, v, run, observed⟩ := (same view).mp left
  have right := (complete run (observed ▸ sent : (observe tool k v).descriptors.passed =
    some [3, 4])).2.2.2.1
  rw [observed] at right
  obtain ⟨k', v', run', rfl⟩ := left
  exact Option.some.inj (((complete run' sent).2.2.2.1).symm.trans right)

/-- An HTTP target can vary in length. Its fixed domain and 32-byte network
    contribute no additional variation, regardless of the key choice. -/
theorem request_equivalence (user : Nat) (tool : String) (a b : Seed) (r s : Protocol.Request) :
    (∀ view, possible user tool a (Privacy.message r.network r.target) view ↔
      possible user tool b (Privacy.message s.network s.target) view) ↔
        r.target.length = s.target.length := by
  rw [traces_iff_length]
  simp only [Privacy.message, List.length_append, r.networkSize, s.networkSize, Nat.add_left_cancel_iff]

open FileIdentity

/-- A successful transaction handoff through the selected file, frozen
    SignerBinding, extracted intent gates and ordered child inputs. The
    decoder models the private seed and the account derived from the public
    key for a fixed environment. It need not be injective. As in the Python
    signer, pair verification happens *after* this handoff. The Rust helper
    separately opens the config path. Its resolved network is checked against
    the frozen signer. Identity of the file itself is not assumed. -/
theorem detached_handoff {digest : Bytes → Bytes} (e : Protocol.Exchange digest)
    (decode : String → Bytes → Option (Seed × String))
    {before opened after : File} {samples : List File} {raw : Bytes}
    (ok : accepted .signer (decide (e.draft.scope.signerEnv = "production")) user
      before.stamp opened.stamp after.stamp raw.length)
    (history : History before (opened :: samples) after)
    (read : Reads 0 samples raw)
    {seed : Seed} (loaded : decode e.draft.scope.signerEnv raw =
      some (seed, e.draft.scope.account))
    {key msg : Attempt user} (run : Run seed e.draft.signingMessage key msg)
    {tool : String} {fds : List Nat}
    (sent : (observe tool key msg).descriptors.passed = some fds) :
    decode e.draft.scope.requestedEnv before.bytes = some (seed, e.selected) ∧
    (e.draft.scope.requestedEnv = "production" → privateFile before.stamp user) ∧
    e.draft.initialAccount = e.selected ∧ e.draft.outbound = e.selected ∧
    e.draft.scope.network = e.nativeNetwork ∧
    contents key = der seed ∧ (contents key).drop 16 = seed.val ∧
    contents msg = digest e.localPayload ∧ contents msg = digest e.draft.payload ∧
    contents key ≠ contents msg := by
  have coherent := coherent_read ok history read
  obtain ⟨ab, bc, _, privateIf, _⟩ := (sampled_identity ..).mp ok
  obtain ⟨_, length, prepared, _, _, _, _, bound, _, initial, outbound⟩ :=
    (Privacy.reaches_signing digest e.draft).mp e.reached
  have env : e.draft.scope.requestedEnv = e.draft.scope.signerEnv := bound.2.2.2.2.2.1
  obtain ⟨_, account, network, _, _, _, _, localDigest, _⟩ :=
    Privacy.intent_before_signature digest e.draft e.size e.selected e.nativeNetwork e.code e.artifact
      e.canonical e.arguments (digest e.localPayload) e.keyBound e.feeValid e.native e.reached
  obtain ⟨keyEq, msgEq, _⟩ := complete run sent
  refine ⟨by rw [env, ← coherent, loaded, account], ?_, initial.trans account,
    outbound.trans account, network, keyEq, by rw [keyEq]; rfl, msgEq.trans localDigest.symm,
    msgEq.trans prepared, ?_⟩
  · intro production
    rw [ab, bc]
    exact privateIf (by simp [restricted, ← env, production])
  · intro same
    have sizes := congrArg List.length same
    rw [keyEq, der_length, msgEq, length] at sizes
    contradiction

end SoraSwap.SigningBoundary
