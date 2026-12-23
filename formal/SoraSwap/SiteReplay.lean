/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteBounds
import SoraSwap.SiteAgreement

/-!
The input is the ordered list of committed, nonempty request identifiers.
Reject reuse. Try each candidate on the current ledger before continuing.
This rechecks funding, registration and policy, without granting authorization.
-/
namespace SoraSwap.SiteReplay
open SiteCandidates (Context candidates forget)
open SiteBounds (assign)
open Ledger (State Op)
open RequestBook (Ticket)
open SourceBatch (Inputs predict)

abbrev History (n : Nat) := List (List (Op n))
abbrev Price (n : Nat) := Ticket → List (Op n) → Prop

variable {n : Nat} {e : Context n} {ks : List Ticket}
  {s : State n} {hs : History n} {key : Ticket}

def Fits (p : Price n) : List Ticket → History n → Prop
  | [], [] => True
  | k :: ks, xs :: rest => xs ≠ [] ∧ p k xs ∧ Fits p ks rest
  | _, _ => False

def priced (env : Inputs n) : Price n := fun k xs => predict env k.1 k.2 = some xs

def possible (e : Context n) : Price n := fun k xs => xs ∈ candidates e k.1 k.2

theorem weaken {p q : Price n} (good : Fits p ks hs)
    (keep : ∀ k ∈ ks, ∀ xs, p k xs → q k xs) : Fits q ks hs := by
  induction ks generalizing hs with
  | nil => cases hs <;> exact good
  | cons k ks ih =>
    cases hs with
    | nil => exact good
    | cons xs rest =>
      exact ⟨good.1,keep _ List.mem_cons_self _ good.2.1,
        ih good.2.2 (fun key h => keep key (List.mem_cons_of_mem _ h))⟩

def localPrice (e : Context n) (f : Ticket → List AssetPath.Site) : Price n :=
  fun k xs => priced (e.atWord (f k)) k xs

theorem choose (once : ks.Nodup) (ok : Fits (possible e) ks hs) :
    ∃ f, Fits (localPrice e f) ks hs := by
  induction ks generalizing hs with
  | nil =>
    cases hs with
    | nil => exact ⟨fun _ => [], trivial⟩
    | cons => contradiction
  | cons k ks ih =>
    cases hs with
    | nil => contradiction
    | cons xs rest =>
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp once
      obtain ⟨w,hit⟩ := SiteCandidates.exact.mp ok.2.1
      obtain ⟨f,tail⟩ := ih unique ok.2.2
      let g := fun a => if a = k then w else f a
      refine ⟨g,ok.1,?_,weaken tail ?_⟩
      · simpa [localPrice,priced,g] using hit
      intro a mem ys h
      have ne : a ≠ k := fun eq => fresh (eq ▸ mem)
      simpa [localPrice,g,ne] using h

theorem together (once : ks.Nodup) :
    Fits (possible e) ks hs ↔ ∃ input : Inputs n, forget input = e ∧ Fits (priced input) ks hs := by
  constructor
  · intro ok
    obtain ⟨f,all⟩ := choose once ok
    exact ⟨assign e f,rfl,weaken all (fun _ _ _ h => SiteBounds.localize h)⟩
  rintro ⟨input,rfl,ok⟩
  exact weaken ok (fun _ _ _ h => SiteCandidates.included h)

def applyBatch (s : State n) (ops : List (Op n)) := Ledger.run (fun _ _ => true) s ops

theorem append (s : State n) (left right : List (Op n)) :
    applyBatch s (left ++ right) = (applyBatch s left).bind (fun t => applyBatch t right) := by
  induction left generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [applyBatch,List.cons_append,Ledger.run]
    cases Ledger.step (fun _ _ => true) s x with
    | none => rfl
    | some u => exact ih u

def scan (e : Context n) (s : State n) : List Ticket → List (History n)
  | [] => [[]]
  | k :: ks =>
    (candidates e k.1 k.2).flatMap fun xs =>
      if xs.isEmpty then [] else
      match applyBatch s xs with
      | none => []
      | some u => (scan e u ks).map (xs :: ·)

theorem cons :
    hs ∈ scan e s (key :: ks) ↔
      ∃ xs rest u, hs = xs :: rest ∧ xs ≠ [] ∧ possible e key xs ∧
        applyBatch s xs = some u ∧ rest ∈ scan e u ks := by
  rw [scan,List.mem_flatMap]
  constructor
  · rintro ⟨xs,mem,here⟩
    split at here
    · contradiction
    · rename_i active
      split at here
      · contradiction
      · rename_i u ran
        obtain ⟨rest,tail,rfl⟩ := List.mem_map.mp here
        exact ⟨xs,rest,u,rfl,by simpa using active,mem,ran,tail⟩
  rintro ⟨xs,rest,u,rfl,nonempty,mem,ran,tail⟩
  exact ⟨xs,mem,by simp [ran,nonempty,tail]⟩

theorem scan_iff :
    hs ∈ scan e s ks ↔ Fits (possible e) ks hs ∧ ∃ t, applyBatch s hs.flatten = some t := by
  induction ks generalizing s hs with
  | nil => cases hs <;> simp [scan,Fits,applyBatch,Ledger.run]
  | cons k ks ih =>
    rw [cons]
    constructor
    · rintro ⟨xs,rest,u,rfl,active,mem,ran,tail⟩
      obtain ⟨ok,t,finish⟩ := ih.mp tail
      exact ⟨⟨active,mem,ok⟩,t,by rw [List.flatten_cons,append,ran]; exact finish⟩
    rintro ⟨good,t,run⟩
    cases hs with
    | nil => contradiction
    | cons xs rest =>
      rw [List.flatten_cons,append] at run
      obtain ⟨u,ran,finish⟩ := Option.bind_eq_some_iff.mp run
      exact ⟨xs,rest,u,rfl,good.1,good.2.1,ran,ih.mpr ⟨good.2.2,t,finish⟩⟩

def histories (e : Context n) (s : State n) (ks : List Ticket) :=
  if ks.Nodup then (scan e s ks).eraseDups else []

def Realizable (e : Context n) (s : State n) (ks : List Ticket) (hs : History n) :=
  ks.Nodup ∧ (∃ input : Inputs n, forget input = e ∧ Fits (priced input) ks hs) ∧
    ∃ t, applyBatch s hs.flatten = some t

theorem exact : hs ∈ histories e s ks ↔ Realizable e s ks hs := by
  by_cases nd : ks.Nodup
  · simp only [histories,nd,ite_true,List.mem_eraseDups,scan_iff,together nd,Realizable,true_and]
  simp [histories,nd,Realizable]

def recover (e : Context n) (s : State n) (ks : List Ticket) :=
  SiteAgreement.single (histories e s ks)

theorem unique :
    recover e s ks = some hs ↔ Realizable e s ks hs ∧ ∀ ys, Realizable e s ks ys → ys = hs := by
  have nd : (histories e s ks).Nodup := by
    unfold histories
    split
    · exact SiteMachine.nodup _
    exact List.nodup_nil
  simp only [recover,SiteAgreement.single_iff nd,exact]

end SoraSwap.SiteReplay
