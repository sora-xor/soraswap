/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Custody

/-!
The CLI key spelling and a packet scanner's credential need not have
identical text. Relate them through the secret selected by the writer.
The exclusion includes copies crossing field and packet boundaries.
-/
namespace SoraSwap.CodeC10ExportPrivacy
open SigningBoundary (Seed der)
open SigningFiles (Bytes)
open SigningKeys.Projection (parse)
open ClientEcho.Projection (signerKey)
open PrivateRecord (utf8)
open KeyCustody (Stored Staged ending)
open CodeC10Events (service observed)
open CodeC10Exposure (Run)
open CodeC10Privacy (stream)
open CodeC10Custody (Recorded)

variable {n : Nat} {α : Type} {r : Run n α} {logs : WriterCustody.Sessions r.p}
  {before after : List (MultiSigner.Row n)} {row : MultiSigner.Row n}
  {k : Nat} {q : CanonicalRequest.Accepted} {raw : Bytes}
  {files : List CodeC10Policy.Loaded} {table : CodeC10Dispatch.Table}
  {sk : Seed} {a : Staged}

/-- A fragment is covered as soon as it includes the complete trimmed
    token. Shorter fragments could still disclose information. -/
def Absent (sk : Seed) (raw : Bytes) :=
  ∀ view ∈ [raw,OutputEscapes.decode raw],
    ¬ List.IsInfix sk.val view ∧ ¬ List.IsInfix (der sk) view ∧
    (∀ key, parse .secret (signerKey key) = some sk →
      ∀ fragment, List.IsInfix (utf8 (signerKey key)) fragment → ¬ List.IsInfix fragment view) ∧
    ∀ file, Stored sk file → ¬ List.IsInfix (ending file).data view

theorem trimmed (key : String) :
    List.IsInfix (utf8 (signerKey key)) (KeyContinuity.content key) := by
  have part : List.IsInfix (signerKey key).toList key.toList :=
    DecodedReply.trimmed AccessLog.Projection.space key
  obtain ⟨left,right,h⟩ := part
  have eq : String.ofList left ++ (signerKey key ++ String.ofList right) = key := by
    have rep := congrArg String.ofList h
    simpa [String.ofList_append] using rep
  refine ⟨utf8 (String.ofList left),utf8 (String.ofList right) ++ utf8 "\n",?_⟩
  rw [KeyContinuity.content,PrivateRecord.utf8_append]
  conv =>
    rhs
    lhs
    rw [← eq]
  simp only [PrivateRecord.utf8_append,List.append_assoc]

theorem excluded (safe : PrivateCoverage.Protected sk raw) : Absent sk raw := by
  intro view inside
  have h : SeedEcho.Safe sk view := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl
    · exact safe.1
    · exact safe.2.1
  have hidden := PrivateRecordPrivacy.no_spelling h
  refine ⟨h.1,h.private_der,?_,?_⟩
  · intro key parsed fragment mem hit
    exact (hidden _ _ parsed).2 (mem.trans hit)
  · intro file stored hit
    rw [stored.secret] at hit
    exact (hidden _ _ stored.selected).2 ((trimmed file.key).trans hit)

def Clean (r : Run n α) (names : CodePublicFrame.Names n) (c : ResponseTokens.Codecs)
    (creds : ClientEcho.Credentials) (idle : List Nat) (texts : List String) :=
  CodeC10Privacy.Checked c creds idle texts names r.s r.xs ((r.calls.map service).map CodePublicFrame.extra)

variable {names : CodePublicFrame.Names n} {c : ResponseTokens.Codecs}
  {creds : ClientEcho.Credentials} {idle : List Nat} {texts : List String}

theorem channels (record : Recorded files table r logs before row after)
    (charged : row.tag = some (k,q))
    (normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service))
    (pass : Clean r names c creds idle texts = true) :
    ∀ ch, Absent (r.p.secret k) (stream ch (r.calls.map observed)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,receipt,_,_,_,_,_,_,_,_,_,protect⟩ := record
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (receipt.identified.symm.trans charged))
  exact fun ch => excluded (protect c creds idle texts names normal pass ch).1

theorem reject {ch : CodeC10Privacy.Channel}
    (record : Recorded files table r logs before row after)
    (charged : row.tag = some (k,q))
    (normal : CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service))
    (stored : Stored (r.p.secret k) a)
    (seen : let out := stream ch (r.calls.map observed)
            ∃ view ∈ [out,OutputEscapes.decode out], List.IsInfix (ending a).data view)
    (c : ResponseTokens.Codecs) (creds : ClientEcho.Credentials) (idle : List Nat) (texts : List String) :
    Clean r names c creds idle texts = false := by
  cases checked : Clean r names c creds idle texts with
  | false => rfl
  | true =>
    obtain ⟨view,mem,leak⟩ := seen
    exact ((channels record charged normal checked ch view mem).2.2.2 a stored leak).elim

end SoraSwap.CodeC10ExportPrivacy
