/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathRules

/-!
Check the converse of the syntactic upper bound on operation origins.
These are witnesses in the guard-independent control-flow model only.
-/
namespace SoraSwap.AssetPath
open AssetAccess (Op Entry Reach)

/-- A short search list suffices to exhibit every current kind at each
    public origin. Other successful paths may be much longer. -/
def samples : List (List Op) :=
  [[.transfer], [.transfer,.transfer], [.mint], [.burn], [.transfer,.mint],
   [.burn,.transfer], [.register,.mint], [.register,.mint,.transfer]]

def Rule.witnessed (r : Rule) : Bool :=
  r.alphabet.all fun op => samples.any fun xs => xs.contains op && r.accept xs

def Live (entries : List Entry) (table : List Rule) : Prop :=
  ∀ e ∈ entries, ∀ op, Reach e.plan op ↔
    ∃ r ∈ table, r.entry = e ∧ ∃ word, Runs e.name r.body word ∧ op ∈ word.map Site.kind

theorem live {entries : List Entry} {table : List Rule}
    (cert : Certified entries table) (w : table.all Rule.witnessed = true) : Live entries table := by
  intro e mem op
  constructor
  · intro hit
    rw [← cert.inventory] at mem
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp mem
    have alphabet := ((Rule.checked (List.all_eq_true.mp cert.checks r seen)).1 op).mp hit
    have sample := List.all_eq_true.mp (List.all_eq_true.mp w r seen) op alphabet
    obtain ⟨ops,_,ok⟩ := List.any_eq_true.mp sample
    obtain ⟨used,accept⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨word,path,rfl⟩ := (accepts_iff ..).mp accept
    exact ⟨r,seen,rfl,word,path,List.contains_iff_mem.mp used⟩
  · rintro ⟨r,seen,rfl,word,run,used⟩
    exact (Rule.allowed (List.all_eq_true.mp cert.checks r seen) run).mapped op used

theorem Live.origin {entries : List Entry} {table : List Rule} (h : Live entries table)
    (cert : Certified entries table) (name : String) (op : Op) :
    name ∈ AssetAccess.origins entries op ↔
      ∃ r ∈ table, r.entry.name = name ∧
        ∃ word, Runs name r.body word ∧ op ∈ word.map Site.kind := by
  rw [AssetAccess.origins_iff]
  constructor
  · rintro ⟨e,mem,rfl,hit⟩
    obtain ⟨r,seen,rfl,path⟩ := (h e mem op).mp hit
    exact ⟨r,seen,rfl,path⟩
  · rintro ⟨r,seen,rfl,path⟩
    have mem : r.entry ∈ entries := by
      rw [← cert.inventory]
      exact List.mem_map.mpr ⟨r,seen,rfl⟩
    exact ⟨r.entry,mem,rfl,(h _ mem op).mpr ⟨r,seen,rfl,path⟩⟩

end SoraSwap.AssetPath
