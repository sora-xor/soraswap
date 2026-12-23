/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyContinuity
import SoraSwap.BrowserExample

/-!
Synthetic file observations for the public signing fixture. Each modeled
read consumes the literal field from a tiny TOML example. Publication
uses two writes with a fresh size check between them.
-/
namespace SoraSwap.KeyContinuityExamples

open KeyContinuity
open FileIdentity (Stamp File)
open SigningKeys.Projection (parse)
open SignedExample (sk)
open BrowserExample (delivery)
open PrivateRecord (utf8 text)
open ClientEcho.Projection (signerKey)

def stamp (length : Nat) (clock : Int) : Stamp := ⟨4,7,9,9,32768,384,1,length,clock,clock⟩

def sample (raw : SigningFiles.Bytes) (clock : Int) : Reading :=
  let f : File := ⟨stamp raw.length clock,raw⟩
  ⟨f,f,[f,f],f,raw⟩

theorem sampled (raw : SigningFiles.Bytes) (time : Int) (reader : FileIdentity.Reader)
    (prod : Bool) (nonempty : 0 < raw.length) (fits : raw.length ≤ FileIdentity.maximum reader) :
    Checked (sample raw time) reader prod 9 := by
  have same (f : File) : FileIdentity.visibleChanges f f := ⟨Int.le_refl _,fun h => False.elim (h rfl)⟩
  refine ⟨(FileIdentity.sampled_identity ..).mpr ⟨rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩,fits⟩,
    .next (same _) (.next (same _) (.next (same _) (.last (same _)))),?_⟩
  let f : File := ⟨stamp raw.length time,raw⟩
  have last := FileIdentity.Reads.eof (0 + raw.length) f
    (by simp [f])
  simpa only [sample,f,List.drop_zero,List.take_length,List.append_nil] using
    FileIdentity.Reads.chunk 0 raw.length f ⟨nonempty,Nat.le_refl _⟩ last

def stage (s : String) : Export :=
  let raw := content s
  let start := stamp 0 1
  let mid := stamp 6 2
  let done := stamp raw.length 3
  ⟨start,[⟨start,start,raw.take 6⟩,⟨mid,mid,raw.drop 6⟩],done,done⟩

theorem staged (s : String) (size : 6 < (content s).length) : Published 9 s (stage s) := by
  have check (n : Nat) (t : Int) : ClientOutput.outputCheck 9 n (stamp 0 1)
      (stamp n t) (stamp n t) := by simp [ClientOutput.outputCheck,stamp]
  let raw := content s
  have finish : ClientOutput.Writes 9 (stamp 0 1) (6 + (raw.drop 6).length)
      ((raw.drop 6).drop (raw.drop 6).length) [] := by
    rw [List.drop_length]
    exact .empty _
  have last := ClientOutput.Writes.step (offset := 6) (n := (raw.drop 6).length) (view := raw.drop 6)
    (check _ 2) (by simp [raw]; omega) (Nat.le_refl _) finish
  rw [List.take_length] at last
  exact ⟨.step (check 0 1) (by decide : 0 < 6) (Nat.le_of_lt size) last,check _ 3⟩

def key := SigningKeys.encode .secret false sk
def raw := utf8 ("[account]\nprivate_key = \"" ++ key ++ "\"\n")
def decode (bytes : SigningFiles.Bytes) := if bytes = raw then some key else none
def file := sample raw 5

theorem frozen : Loaded decode false file file key delivery := by
  have size : 0 < raw.length ∧ raw.length ≤ 1048576 := by decide +kernel
  refine ⟨⟨9,sampled raw _ _ _ size.1 size.2⟩,⟨9,sampled raw _ _ _ size.1 size.2⟩,
    .inl ⟨[],.last ⟨Int.le_refl _,fun h => False.elim (h rfl)⟩⟩,
    by simp [file,sample,decode],by decide +kernel,?_⟩
  have exactKey : signerKey key = key := by
    simpa [key] using ClientEcho.trim_signer (left := []) (right := []) (by simp) (by simp)
      (SigningKeys.parse_encode .secret false sk)
  simp only [file,sample,decode,ite_true,Option.map_some,exactKey]
  rfl

theorem emittedKey : Published 9 key (stage key) :=
  staged _ (by decide +kernel)

/-- Lowercase hex is accepted by the browser. The native canonical file
    check requires uppercase even though both spellings give the same seed. -/
theorem lowerCase :
    parse .secret (signerKey key) = some sk ∧
    PrivateAdmission.read (written (stage key)) = none ∧
    PrivateAdmission.read (content (text sk)) = some sk := by
  have changed : key ≠ text sk := by decide +kernel
  have nonzero : PrivateRecord.Nonzero sk := ⟨0x9d,by decide +kernel,by decide⟩
  refine ⟨(selected frozen rfl).2.2,?_,compatible.mpr ⟨nonzero,rfl⟩⟩
  cases eq : PrivateAdmission.read (written (stage key)) with
  | none => rfl
  | some k => exact False.elim (changed ((native frozen rfl emittedKey).mp eq).2.2)

theorem submission :
    ∃ sig, BrowserSubmission.Bound delivery sig ∧
      DetachedSigning.Attested delivery.sent.tx sk SignedExample.pk
        (DetachedSigning.Projection.digest SignedExample.blake delivery.exchange.localPayload) sig ∧
      DetachedSigning.Attested delivery.sent.http sk SignedExample.pk
        (CanonicalRequest.signed SignedExample.sha delivery.sent.req) delivery.wire.headers.signature := by
  obtain ⟨_,_,sig,_,rfl,bound,inner,outer,_⟩ := delivered frozen rfl emittedKey
  exact ⟨sig,bound,inner,outer⟩

theorem cleanup :
    let path := (stage key).path
    ClientCleanup.Projection.single 9 ⟨"fixture",some (4,7),path,path,path⟩ = true ∧
    ClientCleanup.Projection.single 9 ⟨"fixture",some (4,8),path,path,path⟩ = false ∧
    ClientCleanup.Projection.single 9 ⟨"fixture",some (4,7),path,path,{path with mode := 420}⟩ = false := by
  decide +kernel

def other : SigningBoundary.Seed := ⟨List.replicate 32 17,by simp⟩
def prior := utf8 ("[account]\nprivate_key = \"" ++ text other ++ "\"\n")
def changed (bytes : SigningFiles.Bytes) := if bytes = prior then some (text other) else decode bytes

/-- Both file reads pass independently. The change between reads explains
    why this literal cannot be attributed to the later browser signature. -/
theorem rotation :
    Loaded changed false (sample prior 4) file (text other) delivery ∧
    parse .secret (signerKey (text other)) ≠ some sk ∧
    ¬ SameClock (sample prior 4) file := by
  have diff : raw ≠ prior := by decide +kernel
  have loaded : Loaded changed false (sample prior 4) file (text other) delivery := by
    refine ⟨⟨9,sampled _ _ _ _ (by decide +kernel) (by decide +kernel)⟩,frozen.browser,
      .inl ⟨[],.last ⟨by decide +kernel,fun _ => by decide +kernel⟩⟩,
      by simp [sample,changed],by decide +kernel,?_⟩
    have eq : changed file.raw = decode file.raw := by
      change changed raw = _
      rw [changed,ite_eq_right diff]
      rfl
    rw [eq]
    exact frozen.selected
  have otherKey : parse .secret (signerKey (text other)) ≠ some sk := by
    have unpadded : signerKey (text other) = text other := by
      simpa [text] using ClientEcho.trim_signer (left := []) (right := [])
        (by simp) (by simp) (SigningKeys.parse_encode .secret true other)
    rw [unpadded,text,SigningKeys.parse_encode]
    decide +kernel
  exact ⟨loaded,otherKey,drift loaded otherKey⟩

end SoraSwap.KeyContinuityExamples
