/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherToken
import SoraSwap.PublisherCustody
import SoraSwap.BodyBytes

/-! The Rust binding reader and the output scanner parse the same
visible-ASCII token, including at the shared 65536 byte file limit.
The scanner applies a Unicode line and whitespace policy. -/
namespace SoraSwap.PublisherTokenFile

open ClientEcho (utf8)
open ClientEcho.Projection (signerKey)
open AccessLog.Projection (space)
open PublisherToken (Valid)
open PublisherToken.Projection (stage header)
open KeyContinuity (content written Export)
open ManifestCustody (Session Ready captures)
open PrivateToken (token)
open PublisherCleanup (Plan)

variable {s : String} {u : Session} {e : Export} {xs : List FileCustody.Action}

theorem ascii (valid : Valid s) {c : Char} (mem : c ∈ s.toList) :
    33 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  have encoded : utf8 s = s.toList.flatMap String.utf8EncodeChar := by
    simpa [utf8] using BodyBytes.utf8 s.toList
  have bounds (b) (h : b ∈ String.utf8EncodeChar c) : 33 ≤ b.toNat ∧ b.toNat ≤ 126 :=
    valid.2.2 b (encoded.symm ▸ List.mem_flatMap.mpr ⟨c,mem,h⟩)
  change 33 ≤ c.val.toNat ∧ c.val.toNat ≤ 126
  unfold String.utf8EncodeChar at bounds
  dsimp only at bounds
  split at bounds
  · have good := bounds _ List.mem_cons_self
    rw [UInt8.toNat_ofNat'] at good
    omega
  · split at bounds
    · have bad := (bounds _ List.mem_cons_self).2
      rw [UInt8.toNat_ofNat'] at bad
      omega
    · split at bounds <;>
        have bad := (bounds _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 <;>
        rw [UInt8.toNat_ofNat'] at bad <;> omega

theorem alphabet (valid : Valid s) :
    (∀ c ∈ s.toList, PrivateToken.content c = true) ∧ signerKey s = s := by
  have visible : ∀ c ∈ s.toList, space c = false := by
    intro c h
    have range := ascii valid h
    simp [space]
    omega
  have keep (cs : List Char) (all : ∀ c ∈ cs, space c = false) :
      cs.dropWhile space = cs := by
    cases cs with
    | nil => rfl
    | cons c cs => exact List.dropWhile_cons_of_neg (by simp [all c (by simp)])
  constructor
  · intro c h
    have range := ascii valid h
    simp [PrivateToken.content]
    omega
  · unfold signerKey DecodedReply.trim
    rw [keep _ visible,keep _ (by simpa using visible),List.reverse_reverse,String.ofList_toList]

theorem stage_eq (s : String) : stage s = content s := by
  unfold content
  rw [PrivateRecord.utf8_append]
  rfl

theorem scanned (valid : Valid s) : token (stage s) = some s := by
  have size : ¬(stage s).length > FileIdentity.maximum .token := by
    have h := valid.1
    simp [stage,FileIdentity.maximum]
    omega
  have parsed : PrivateRecord.chars (stage s) = some (s ++ "\n") :=
    PrivateRecord.chars_iff.mpr (stage_eq s)
  have nonempty : s.toList ≠ [] := by
    intro empty
    have eq : s = "" := by rw [← String.ofList_toList (s := s),empty]
    exact valid.2.1 (by rw [eq]; rfl)
  obtain ⟨line,trim⟩ := alphabet valid
  have lf : "\n".toList = ['\n'] := rfl
  have stop : ['\n'].takeWhile PrivateToken.content = [] := by decide
  have endline : PrivateToken.ending ['\n'] = true := by decide
  simp [token,size,parsed,lf,List.takeWhile_append_of_pos line,stop,endline,trim,nonempty]

theorem agreement (ready : Ready u s e xs) (valid : Valid s) :
    let reads := captures u (ManifestCustody.stage u xs)
    header false reads.1 = some (utf8 s) ∧ reads.2.bind token = some s := by
  rw [ManifestCustody.same_bytes ready,(KeyContinuity.emitted ready.1).1,← stage_eq]
  exact ⟨(PublisherToken.header_iff ..).mpr ⟨valid,rfl⟩,scanned valid⟩

theorem privacy (ready : Ready u s e xs) {other : String}
    (size : (utf8 s).length = (utf8 other).length) (vs : Valid s) (vt : Valid other)
    (args : PublisherToken.Public) (path : Option String) {env next : PublisherToken.Env}
    (same : PublisherToken.Projection.childEnv env = PublisherToken.Projection.childEnv next) :
    PublisherToken.Projection.launch args env s path =
      PublisherToken.Projection.launch args next other path ∧
    ∃ file ys, Ready u other file ys ∧ file.initial = e.initial ∧
      ∀ name (p : Plan),
        StagePrivacy.view u.user u.writer (PublisherCustody.trace u e xs name p) =
        StagePrivacy.view u.user u.writer (PublisherCustody.trace u file ys name p) := by
  have ne {a : String} (h : Valid a) : a ≠ "" := fun eq => h.2.1 (by rw [eq]; rfl)
  refine ⟨PublisherToken.child_noninterference args path (ne vs) (ne vt) same,
    PublisherCustody.privacy ready ?_⟩
  simp [← stage_eq,stage,size]

end SoraSwap.PublisherTokenFile
