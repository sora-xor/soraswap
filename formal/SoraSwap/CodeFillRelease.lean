/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillBatch
import SoraSwap.CodeFillPublic

/-!
A list of successful swaps may come from different histories with
different signing populations. The complete rendering is determined
by the ordered trade fields. The release decision can depend on the
private scan, so compare released bytes only when both scans pass.
-/
namespace SoraSwap.CodeFillRelease
open CodeFillBatch (Payment Protected output release)
open CodeFillPublic (Trade fields)
open CodePoolPrivacy (Chunks)
open ClientEcho (utf8)
open CanonicalRequest (Bytes)

def trade (a : Payment) := fields a.h a.s a.names a.scope

def publish (trades : List Trade) (prior later : Chunks) :=
  prior ++ trades.flatMap Trade.render ++ later

theorem receipt (a : Payment) :
    a.output = some (trade a).render ∧ (trade a).ops = a.s.call.inv.ops := by
  rw [a.exact]
  exact ⟨congrArg some (CodeFillPublic.rendered a.result _ _),
    CodeFillPublic.movements a.result _ _⟩

variable {xs ys : List Payment} {prior later files other : Chunks}

theorem reconstructed (xs : List Payment) (prior later : Chunks) :
    output xs prior later = some (publish (xs.map trade) prior later) := by
  rw [CodeFillBatch.rendered]
  have each : xs.flatMap Payment.render = (xs.map trade).flatMap Trade.render := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih]
      exact congrArg (fun v => v ++ _) (CodeFillPublic.rendered a.result a.names a.scope)
  rw [CodeFillBatch.render,each]
  rfl

theorem independent (same : xs.map trade = ys.map trade) (prior later : Chunks) :
    output xs prior later = output ys prior later := by
  rw [reconstructed,reconstructed,same]

theorem agreed (same : xs.map trade = ys.map trade)
    (left : release xs prior later = some files) (right : release ys prior later = some other) :
    files = other ∧ files = publish (xs.map trade) prior later ∧
      ∀ a ∈ xs ++ ys, Protected a (files.map Prod.snd).flatten := by
  obtain ⟨first,_,secure⟩ := CodeFillBatch.protectedOutput left
  obtain ⟨second,_,secure'⟩ := CodeFillBatch.protectedOutput right
  have equal := first.symm.trans ((independent same prior later).trans second)
  obtain rfl := Option.some.inj equal
  refine ⟨rfl,Option.some.inj (first.symm.trans (reconstructed _ _ _)),?_⟩
  intro a mem
  exact (List.mem_append.mp mem).elim (secure a) (secure' a)

def views (files : Chunks) : List Bytes :=
  let raw := (files.map Prod.snd).flatten
  [raw,OutputEscapes.decode raw]

theorem veto {a : Payment} {token : String} (mem : a ∈ xs)
    (privateToken : ClientEcho.Covered a.codecs a.creds token)
    (hit : ∃ view ∈ views (publish (xs.map trade) prior later), List.IsInfix (utf8 token) view) :
    release xs prior later = none := by
  cases ran : release xs prior later with
  | none => rfl
  | some fs =>
    obtain ⟨visible,_,safe⟩ := CodeFillBatch.protectedOutput ran
    rw [reconstructed] at visible
    cases visible
    obtain ⟨raw,decoded⟩ := (safe a mem).credentials token privateToken
    obtain ⟨view,inside,found⟩ := hit
    simp only [views,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl|rfl
    · exact False.elim (raw found)
    · exact False.elim (decoded found)

end SoraSwap.CodeFillRelease
