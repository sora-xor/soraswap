/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanReceipt

/-!
Assemble the complete rendered output from the actual posting reads.
Release only a nonempty batch accepted by every participant's scan.
The release decision can vary with private inputs.
-/
namespace SoraSwap.CodePlanRelease
open CodeFillBatch (Payment Protected)
open CodeFillRelease (trade publish views)
open CodePoolPrivacy (Chunks)
open CodePlanReceipt (disclose)
open ClientEcho (utf8)

def receipt (a : Payment) : Option Chunks := do
  let (payment,offsets) ← disclose a
  return payment ++ CodeFillProtection.offsets offsets

def output (xs : List Payment) (prior later : Chunks) :=
  (xs.mapM receipt).map fun entries => prior ++ entries.flatten ++ later

def release (xs : List Payment) (prior later : Chunks) : Option Chunks := do
  let files ← output xs prior later
  guard (!xs.isEmpty && xs.all fun a => a.scan files)
  return files

theorem rendered (a : Payment) : receipt a = a.output := by
  rw [receipt,CodePlanReceipt.captured,a.exact]
  rfl

theorem assembled (xs : List Payment) (prior later : Chunks) :
    output xs prior later = CodeFillBatch.output xs prior later := by
  rw [output,funext rendered]
  rfl

theorem checked (xs : List Payment) (prior later : Chunks) :
    release xs prior later = CodeFillBatch.release xs prior later := by
  rw [release,assembled]
  rfl

variable {xs ys : List Payment} {prior later files other : Chunks}

theorem exact :
    release xs prior later = some files ↔
      files = publish (xs.map trade) prior later ∧ xs ≠ [] ∧ ∀ a ∈ xs, a.scan files = true := by
  have same := (CodeFillBatch.rendered xs prior later).symm.trans
    (CodeFillRelease.reconstructed xs prior later)
  rw [checked,CodeFillBatch.released,Option.some.inj same]

theorem independent (same : xs.map trade = ys.map trade) (prior later : Chunks) :
    output xs prior later = output ys prior later := by
  rw [assembled,assembled,CodeFillRelease.independent same]

theorem protectedOutput (left : release xs prior later = some files) :
    files = publish (xs.map trade) prior later ∧ ∀ a ∈ xs,
      CodePlanReceipt.Matched a ∧ Protected a (files.map Prod.snd).flatten := by
  obtain ⟨eq,_,all⟩ := exact.mp left
  exact ⟨eq,fun a mem => ⟨CodePlanReceipt.matched a,Payment.protectedOutput (all a mem)⟩⟩

theorem agreed (same : xs.map trade = ys.map trade)
    (left : release xs prior later = some files) (right : release ys prior later = some other) :
    files = other ∧ ∀ a ∈ xs ++ ys, Protected a (files.map Prod.snd).flatten := by
  rw [checked] at left right
  obtain ⟨eq,_,safe⟩ := CodeFillRelease.agreed same left right
  exact ⟨eq,safe⟩

theorem veto {a : Payment} {token : String} (mem : a ∈ xs)
    (privateToken : ClientEcho.Covered a.codecs a.creds token)
    (hit : ∃ view ∈ views (publish (xs.map trade) prior later), List.IsInfix (utf8 token) view) :
    release xs prior later = none := by
  rw [checked]
  exact CodeFillRelease.veto mem privateToken hit

theorem blocked {a : Payment} {text token : String} (mem : a ∈ xs) (hit : text ∈ a.texts)
    (nonempty : token ≠ "") (form : token = text ∨ token = a.codecs.jsonEscape text ∨
      token = a.codecs.urlQuote text ∨ token = a.codecs.base64 text)
    (leak : ∃ view ∈ views (publish (xs.map trade) prior later), List.IsInfix (utf8 token) view) :
    release xs prior later = none := by
  cases status : release xs prior later with
  | none => rfl
  | some fs =>
    obtain ⟨rfl,all⟩ := protectedOutput status
    obtain ⟨raw,decoded⟩ := (all a mem).2.approved.sensitive text hit token nonempty form
    obtain ⟨view,inside,found⟩ := leak
    simp only [views,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl
    · exact False.elim (raw found)
    · exact False.elim (decoded found)

end SoraSwap.CodePlanRelease
