/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterKey
import SoraSwap.WriterExample
import SoraSwap.DlmmKeyExamples

/-! Start from the signed deposit's journal row and select its earliest
    delivery and actual configuration before applying the CLI output theorem. -/
namespace SoraSwap.WriterKeyExamples
open PermitFunding (people)
open DlmmAuditExamples (history deposit before delivery policy approval accepted picked)
open DlmmKeyExamples (checked coherent loaded)
open WriterExample (row)
open LiquidityPostedExamples (opening)
open KeyContinuityExamples (decode file key stage emittedKey)
open MultiSigner (events journal)
open WriterKey (Signed)

theorem linked :
    SharedSafety.Protected history 0 ∧
    SharedSafety.Earliest before 0 accepted 0 delivery ∧
    Signed (p := people) policy.users 0 accepted (WriterBody.input approval.ticket) 0 delivery := by
  have rows : journal opening history = [] ++ row :: [] := rfl
  obtain ⟨l,x,r,_,_,_,_,_,a,req,receipt,secure,j,d,early,signed⟩ :=
    WriterKey.atRow coherent checked (fun _ => rfl) rows
  have split := receipt.history
  simp [history,before,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,rfl,rfl,rfl⟩
  have same := Option.some.inj ((PostedHistory.lookup_iff.mpr receipt.approved).symm.trans picked)
  subst a
  have tag : some (0,accepted) = some (0,req) := receipt.tag
  have identical : accepted = req := (Prod.mk.inj (Option.some.inj tag)).2
  subst req
  obtain ⟨left,right,whereAt,_⟩ := early.2
  have sent : SignerTimeline.Event.send (p := people) j (.browser d) ∈ events before := by
    change events before = _ at whereAt
    rw [whereAt]; simp
  obtain ⟨rfl,rfl⟩ := DlmmKeyExamples.only sent
  exact ⟨secure.privateKey,early,signed⟩

theorem excluded {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
    {files : List (Bool × SigningFiles.Bytes)}
    (same : creds.privateKey = some key) (safe : ClientEcho.Projection.passed codecs creds files = true) :
    let raw := (files.map Prod.snd).flatten
    PrivateRecordPrivacy.TextSafe SignedExample.sk raw ∧
    ∀ view ∈ [raw,OutputEscapes.decode raw],
      ¬ List.IsInfix (KeyContinuity.written (stage key)) view ∧
      ¬ List.IsInfix (SigningBoundary.der SignedExample.sk) view := by
  exact (WriterKey.protectedOutput linked.2.2 loaded rfl emittedKey
    (same.trans loaded.literal.symm) safe).2

end SoraSwap.WriterKeyExamples
