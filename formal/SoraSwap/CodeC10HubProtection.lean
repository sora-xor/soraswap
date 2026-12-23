/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubTransition

/-! Protect the scoped keys and complete stored records of both
accepted snapshots as well as all signed argument encodings.
The point witnesses themselves stay inside the verifier. -/
namespace SoraSwap.CodeC10HubProtection
open CodeC10HubTransition (Evidence)
open CodeC10HubLayout (Bound paths fields)
open CodeC10IntervalOutput (Hidden hidden)
open CodeC10Intervals (starts)
open CodeC10ArgumentOutput (clear)
open StatePoint (Proof Store read)
open StateCell (Codec base)
open SigningFiles (Bytes)
open AssetIntent (Ticket)
open ResponseTokens (Codecs)

def payloads (ps : List Proof) := ps.filterMap fun p => p.answer.result

def records (t : Ticket) (ps : Evidence) :=
  paths t.address ++ payloads ps.before ++ payloads ps.after

def screen (c : Codec) (forms : Codecs) (t : Ticket) (ps : Evidence) (raw : Bytes) :=
  CodeC10HubPrivacy.screen c.profile c.network forms t raw &&
  starts (clear (records t ps)) raw

def Private (c : Codec) (forms : Codecs) (t : Ticket) (ps : Evidence) (raw : Bytes) :=
  CodeC10HubPrivacy.Private c.profile c.network forms t raw ∧ Hidden (records t ps) raw

variable {ps : Evidence} {c : Codec} {forms : Codecs} {t : Ticket} {raw : Bytes}

theorem screened : screen c forms t ps raw = true ↔ Private c forms t ps raw := by
  rw [screen,Bool.and_eq_true,CodeC10HubPrivacy.screened,hidden]
  rfl

theorem contains {proofs : List Proof} {path value : Bytes}
    (found : CodeC10HubLayout.sparse proofs path = some value) : value ∈ payloads proofs := by
  unfold CodeC10HubLayout.sparse StateJournal.opening at found
  simp only [Option.join_eq_some_iff,Option.map_eq_some_iff] at found
  obtain ⟨p,member,hit⟩ := found
  exact List.mem_filterMap.mpr ⟨p,List.mem_of_find?_eq_some member,hit⟩

def Safe (address : String) (db : Store) (raw : Bytes) :=
  ∀ f ∈ fields, ∃ bytes, read db (base address f.1) = some bytes ∧
    Hidden [base address f.1,bytes] raw

theorem recordsSafe {proofs : List Proof} {db : Store} {xs : List AssetValues.Value}
    (p : Private c forms t ps raw) (bound : Bound c t.address db proofs xs)
    (part : proofs = ps.before ∨ proofs = ps.after) : Safe t.address db raw := by
  intro f mem
  obtain ⟨v,hit,actual⟩ := bound.present f mem
  refine ⟨v,actual,fun bs h => p.2 bs ?_⟩
  rcases List.mem_cons.mp h with rfl|other
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
  · cases List.mem_singleton.mp other
    rcases part with rfl|rfl
    · exact List.mem_append_left _ (List.mem_append_right _ (contains hit))
    · exact List.mem_append_right _ (contains hit)

end SoraSwap.CodeC10HubProtection
