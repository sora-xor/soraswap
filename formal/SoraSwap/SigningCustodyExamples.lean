/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningCustody

/-!
Symbolic seeds, synthetic message and signature bytes. The signing input
uses two 24-byte writes. An interrupted variant stops after the first,
which already contains eight seed bytes. Verification reuses descriptor
three for the message and descriptor four for the public key.
-/
namespace SoraSwap.SigningCustodyExamples

open SigningFiles (Attempt Sample Bytes Writes allowed descriptor_guard stage)
open SigningBoundary (Seed der der_length)
open SigningResult.Projection (publicDer)
open SignerProcess (Parent Ready args stageChild)
open SigningCustody

def sample (n : Nat) : Sample := ⟨false,true,384,7,0,n⟩

theorem permitted {fd : Nat} (above : 2 < fd) (n : Nat) : allowed 7 fd n (sample n) := by
  exact (descriptor_guard ..).mpr ⟨above,rfl,rfl,rfl,rfl,rfl,rfl⟩

def once (fd : Nat) (above : 2 < fd) (data : Bytes) (nonempty : 0 < data.length) : Attempt 7 :=
  .opened fd data [⟨sample 0,data.take data.length⟩] (some (sample data.length)) (by
    apply Writes.write (permitted above 0) nonempty (Nat.le_refl _)
    rw [Nat.zero_add,List.drop_length]
    exact .ready (permitted above _))

def buffer (sk : Seed) : Attempt 7 :=
  .opened 3 (der sk) [⟨sample 0,(der sk).take 24⟩,⟨sample 24,((der sk).drop 24).take 24⟩]
    (some (sample 48)) (by
      apply Writes.write (permitted (by decide : 2 < 3) 0) (by decide : 0 < 24) (by rw [der_length]; decide)
      apply Writes.write (permitted (by decide : 2 < 3) 24) (by decide : 0 < 24)
        (by rw [List.length_drop,der_length]; decide)
      rw [List.drop_drop,show 24 + 24 = (der sk).length by rw [der_length]]
      rw [List.drop_length,der_length]
      exact .ready (permitted (by decide : 2 < 3) 48))

def stopped (sk : Seed) : Attempt 7 :=
  .opened 3 (der sk) [⟨sample 0,(der sk).take 24⟩] none
    (.write (permitted (by decide : 2 < 3) 0) (by decide : 0 < 24)
      (by rw [der_length]; decide) (.stopped ..))

def msg : Bytes := [11,12,13]
def raw : Bytes := List.replicate 64 23
def table : Table := put (fun _ => none) 8 (some ⟨.ambient,[1]⟩)
def message := once 4 (by decide) msg (by decide)
def signing (sk : Seed) := [buffer sk,message]
def failed (sk : Seed) := [stopped sk,message]

def verifying (pk : Seed) := [once 4 (by decide) (publicDer pk) (by simp [publicDer]),
  once 3 (by decide) msg (by decide),once 5 (by decide) raw (by decide)]

theorem signReady (sk : Seed) :
    Ready [der sk,msg] (signing sk) ∧ (stage (signing sk)).passed = some [3,4] := by
  exact ⟨⟨.cons rfl (.cons rfl .nil),by change [3,4].Nodup; decide⟩,rfl⟩

theorem verifyReady (pk : Seed) :
    Ready [publicDer pk,msg,raw] (verifying pk) ∧ (stage (verifying pk)).passed = some [4,3,5] := by
  exact ⟨⟨.cons rfl (.cons rfl (.cons rfl .nil)),by change [4,3,5].Nodup; decide⟩,rfl⟩

theorem failure (sk : Seed) (p : Parent) (tool : String) :
    mounted table .sign (failed sk) 3 = some ⟨.privateDer,(der sk).take 24⟩ ∧
    (stage (failed sk)).acquired = [3] ∧ (stage (failed sk)).closed = [3] ∧
    pass table .sign (failed sk) = none ∧ child table .sign (failed sk) p tool = none ∧
    after table .sign (failed sk) = table := by
  have vacantKey : vacant table (failed sk) := by
    change ∀ k ∈ [3], table k = none
    simp [table,put]
  refine ⟨?_,rfl,rfl,interrupted .sign p tool (by change [3].Nodup; decide) vacantKey rfl⟩
  simp [mounted,install,opened,failed,stopped,put,origin]

theorem reuse (sk pk : Seed) (q : Parent) (checker : String) :
    Separated table sk pk msg raw (signing sk) (verifying pk) ∧
    mounted table .sign (signing sk) 3 = some ⟨.privateDer,der sk⟩ ∧
    after table .sign (signing sk) 3 = none ∧
    mounted (after table .sign (signing sk)) .verify (verifying pk) 3 =
      some ⟨.verifyingMessage,msg⟩ ∧
    child (after table .sign (signing sk)) .verify (verifying pk) q checker =
      some ⟨args checker [4,3,5],[],none,.pipe,.discard,[(4,publicDer pk),(3,msg),(5,raw)]⟩ := by
  obtain ⟨sign,sent⟩ := signReady sk
  obtain ⟨verify,checked⟩ := verifyReady pk
  have empty : vacant table (signing sk) := by
    change ∀ k ∈ [3,4], table k = none
    simp [table,put]
  have second : vacant (after table .sign (signing sk)) (verifying pk) := by
    rw [restored .sign sign.2 empty]
    change ∀ k ∈ [4,3,5], table k = none
    simp [table,put]
  have safe := separated sign verify empty second
  refine ⟨safe,?_,safe.cleared 3 (.head _),rfl,?_⟩
  · have data := (SignerProcess.prepared sign.1 sent).1
    have done := (List.cons.inj data).1
    change some (⟨.privateDer,SigningBoundary.contents (buffer sk)⟩ : File) = _
    rw [done]
  · rw [(safe.process q q checker checker).2]
    exact (SignerProcess.staging q checker verify checked).2.2.2.1

/-- A later, independent verification can reuse a descriptor from a
    failed attempt. A failed signing process itself launches no child. -/
theorem retry (sk pk : Seed) (q : Parent) (checker : String) :
    child table .sign (failed sk) q checker = none ∧
    child (after table .sign (failed sk)) .verify (verifying pk) q checker =
      some ⟨args checker [4,3,5],[],none,.pipe,.discard,[(4,publicDer pk),(3,msg),(5,raw)]⟩ ∧
    after (after table .sign (failed sk)) .verify (verifying pk) = table := by
  obtain ⟨_,_,_,_,absent,empty⟩ := failure sk q checker
  obtain ⟨safe,_,_,_,sent⟩ := reuse sk pk q checker
  refine ⟨absent,?_⟩
  rw [empty]
  simpa only [safe.first] using And.intro sent safe.final

end SoraSwap.SigningCustodyExamples
