/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestISA
import SoraSwap.CodeC10Policy

/-! Whole-image coverage. Inspect every instruction, including unreachable
words. Derive the callable table and the literal values from the image.
The count and scan depth supplied by the generator are checked here. -/
namespace SoraSwap.CodeC10GuestCatalog
open CodeC10Policy (Loaded)
open CodeC10Image (text raw File Root)
open CodeC10Directory (directory lookup)
open CodeC10Control (project)
open CodeC10ControlStep (fetchAt)
open CodeC10BytePC (index fits)
open CodeC10Word (decode Inst)
open CodeC10GuestISA (lower)
open CodeQuoteIR (Shape)

def present (ss : List Shape) (i : Nat) := (ss.find? (fun s => s.root == i)).isSome

def covered (f : File) (ss : List Shape) (i : Nat) (inst : Inst) : Bool :=
  (lower f inst).isSome && match project i inst with
    | .call target => present ss target
    | _ => true

def scan (f : File) (ss : List Shape) (t : CodeFlow.Text) : Nat → Nat → Bool
  | 0,i => i >= t.size || match decode (CodeFlow.fetch t i) with
    | none => false
    | some inst => covered f ss i inst
  | d+1,i => scan f ss t d i && scan f ss t d (i + (1 <<< d))

def check (x : Loaded) (depth count : Nat) : Bool :=
  match directory x.file with
  | none => false
  | some ss =>
    ss.length == count && decide (ss.Pairwise (fun a b => a.root < b.root)) &&
    ss.all (fun s => s.root < (text x.file).size) &&
    x.directory.all (fun r => present ss (r.address / 4)) &&
    (text x.file).size ≤ (1 <<< depth) && scan x.file ss (text x.file) depth 0

structure Complete (f : File) (rs : List Root) (count : Nat) : Prop where
  shapes : ∃ ss, directory f = some ss ∧ ss.length = count ∧
    ss.Pairwise (fun a b => a.root < b.root) ∧ ∀ s ∈ ss, s.root < (text f).size
  entries : ∀ r ∈ rs, ∃ s, lookup f (r.address / 4) = some s
  code : ∀ i, i < (text f).size → ∃ inst a,
    decode (raw f i) = some inst ∧ lower f inst = some a ∧
    ∀ target, project i inst = .call target → ∃ s, lookup f target = some s

variable {f : File} {ss : List Shape} {i pos depth count : Nat} {t : CodeFlow.Text}
  {x : Loaded}

theorem covers (h : scan f ss t depth pos) (lo : pos ≤ i)
    (hi : i < pos + (1 <<< depth)) (live : i < t.size) :
    ∃ inst, decode (CodeFlow.fetch t i) = some inst ∧ covered f ss i inst := by
  induction depth generalizing pos with
  | zero =>
    have eq : pos = i := by simp only [Nat.shiftLeft_zero] at hi; omega
    subst pos
    rw [scan] at h
    cases seen : decode (CodeFlow.fetch t i) with
    | none => simp [seen,Nat.not_le.mpr live] at h
    | some v => exact ⟨v,rfl,by simpa [seen,Nat.not_le.mpr live] using h⟩
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at hi
    by_cases side : i < pos + (1 <<< n)
    · exact ih h.1 lo side
    · exact ih h.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

theorem complete (ok : check x depth count) : Complete x.file x.directory count := by
  rw [check] at ok
  split at ok <;> try contradiction
  rename_i ss seen
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨len,order⟩,live⟩,entries⟩,bound⟩,all⟩ := ok
  refine ⟨⟨ss,seen,len,order,live⟩,?_,?_⟩
  · intro r mem
    simpa only [lookup,seen,Option.bind_some] using Option.isSome_iff_exists.mp (entries r mem)
  intro i valid
  obtain ⟨inst,decoded,h⟩ := covers all (Nat.zero_le i) (by omega) valid
  rw [CodeImage.fetch_eq] at decoded
  rw [covered,Bool.and_eq_true] at h
  obtain ⟨a,good⟩ := Option.isSome_iff_exists.mp h.1
  refine ⟨inst,a,decoded,good,?_⟩
  intro target eq
  have hit := h.2
  rw [eq] at hit
  simpa only [lookup,seen,Option.bind_some] using Option.isSome_iff_exists.mp hit

theorem executable (c : Complete x.file x.directory count) {pc inst}
    (hit : fetchAt x.file pc = some inst) : ∃ a, lower x.file inst = some a := by
  obtain ⟨i,idx,dec⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,a,h,ready,_⟩ := c.code i (((CodeC10BytePC.lookup (fits x.proof)).mp idx).1)
  cases Option.some.inj (h.symm.trans dec)
  exact ⟨a,ready⟩

def Catalog (files : List Loaded) := ∀ x ∈ files, ∃ n, Complete x.file x.directory n

theorem cons {xs : List Loaded} (first : Complete x.file x.directory count) (rest : Catalog xs) :
    Catalog (x::xs) := by
  intro y mem
  rcases List.mem_cons.mp mem with eq|later
  · subst y; exact ⟨_,first⟩
  · exact rest _ later

theorem empty : Catalog [] := by
  intro x mem
  contradiction

end SoraSwap.CodeC10GuestCatalog
