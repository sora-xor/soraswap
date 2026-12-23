/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10VaultAudit
import SoraSwap.CodeC10IntervalOutput

/-! Keep state proofs local. Also screen account and name strings
individually, including the names of completed requests. -/
namespace SoraSwap.CodeC10VaultPrivacy
open CodeC10VaultAudit (Evidence Frame)
open CodeC10VaultBook (Names)
open VaultBatch (Registry)
open CodeC10IntervalOutput (Hidden hidden subset)
open StateRoot (Bytes)
open StatePoint (Proof)
open ResponseTokens (Codecs forms)
open ClientEcho (utf8)

variable {n m v : Nat} {names : Names n v} {c : Registry n m v}
    {codec : Codecs} {es : List Evidence} {out : Bytes}

def records (p : Proof) := p.path :: p.answer.result.toList

def texts (names : Names n v) (c : Registry n m v) :=
  (List.finRange v).map c.name ++ (List.finRange m).map c.request ++
  (List.finRange n).map names.account

def strings (codec : Codecs) (words : List String) :=
  (((words.flatMap (forms codec)).filter fun s => !s.isEmpty).map utf8)

def needles (codec : Codecs) (names : Names n v) (c : Registry n m v) (es : List Evidence) :=
  strings codec (texts names c) ++ es.flatMap fun e => (e.prior ++ e.after).flatMap records

def screen (codec : Codecs) (names : Names n v) (c : Registry n m v)
    (es : List Evidence) (out : Bytes) :=
  CodeC10Intervals.starts (CodeC10ArgumentOutput.clear (needles codec names c es)) out

def Private (codec : Codecs) (names : Names n v) (c : Registry n m v)
    (es : List Evidence) (out : Bytes) :=
  (∀ s ∈ texts names c, ∀ word ∈ forms codec s, word ≠ "" → Hidden [utf8 word] out) ∧
  ∀ e ∈ es, ∀ p ∈ e.prior ++ e.after, Hidden (records p) out

theorem screened :
    screen codec names c es out = true ↔ Private codec names c es out := by
  rw [screen,hidden]
  constructor
  · intro ok
    constructor
    · intro s hit word written nonempty
      apply subset ok
      intro b mem
      cases List.mem_singleton.mp mem
      exact List.mem_append_left _ (List.mem_map.mpr ⟨word,
        List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,hit,written⟩,by simp [nonempty]⟩,rfl⟩)
    · intro e hit p stored
      exact subset ok fun _ mem => List.mem_append_right _
        (List.mem_flatMap.mpr ⟨e,hit,List.mem_flatMap.mpr ⟨p,stored,mem⟩⟩)
  · intro ok b mem
    rcases List.mem_append.mp mem with text | opening
    · obtain ⟨word,chosen,rfl⟩ := List.mem_map.mp text
      obtain ⟨used,nonempty⟩ := List.mem_filter.mp chosen
      obtain ⟨s,hit,form⟩ := List.mem_flatMap.mp used
      exact ok.1 s hit word form (by simpa using nonempty) _ List.mem_cons_self
    · obtain ⟨e,hit,was⟩ := List.mem_flatMap.mp opening
      obtain ⟨p,seen,member⟩ := List.mem_flatMap.mp was
      exact ok.2 e hit p seen b member

theorem identifiers (ok : Private codec names c es out) :
    (∀ k, c.name k ≠ "" → Hidden [utf8 (c.name k)] out) ∧
    (∀ i, c.request i ≠ "" → Hidden [utf8 (c.request i)] out) ∧
    (∀ a, names.account a ≠ "" → Hidden [utf8 (names.account a)] out) := by
  refine ⟨fun k => ok.1 _ ?_ _ List.mem_cons_self,
    fun i => ok.1 _ ?_ _ List.mem_cons_self,fun a => ok.1 _ ?_ _ List.mem_cons_self⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange k)))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange a))

theorem opening {fs : List Frame} {f : Frame} {p : Proof}
    (ok : Private codec names c (fs.map Frame.data) out)
    (seen : f ∈ fs) (used : p ∈ f.prior ++ f.after) :
    Hidden [p.path] out ∧ ∀ b, p.answer.result = some b → Hidden [b] out := by
  have protectedRow := ok.2 _ (List.mem_map_of_mem seen) p used
  refine ⟨subset protectedRow (fun _ h => by cases List.mem_singleton.mp h; exact List.mem_cons_self),
    fun b h => subset protectedRow ?_⟩
  intro bytes member
  cases List.mem_singleton.mp member
  simp [records,h]

theorem denied {b : Bytes} (present : b ∈ needles codec names c es)
    (hit : List.IsInfix b out) : screen codec names c es out = false := by
  have whole : List.IsInfix out out := ⟨[],[],by simp⟩
  cases ok : screen codec names c es out with
  | false => rfl
  | true => exact (hidden.mp ok b present out whole out out .literal whole hit).elim

end SoraSwap.CodeC10VaultPrivacy
