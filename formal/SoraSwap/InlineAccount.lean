/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineEnrollment

/-!
The protected curl wrapper supplies no token files. Check that the
inline credential of this particular scan accounts for all signing reads.
This additional offline test is independent of the response content.
-/
namespace SoraSwap.InlineAccount

open ClientEcho (Credentials)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation Stable event)
open InlineSource (Input Admitted Supplied load)
open InlineEnrollment (SuppliedKey Provided)
open SigningBoundary (Seed)
open PrivateSelection (Chosen Material)
open SignerTimeline (Population Event)

def selected (derive : Derive) (c : Credentials) :=
  c.privateKey.bind (InlineAdmission.read derive)

def matchesKey (derive : Derive) (c : Credentials) {p : Population} : Observation p → Bool
  | .browser i _ a => a.file.isNone && selected derive c == some (p.secret i)
  | .other i _ | .detached i _ => selected derive c == some (p.secret i)
  | .key _ | .password _ => true

def check (derive : Derive) (c : Credentials) {p : Population} (xs : List (Observation p)) :=
  c.files.isEmpty && xs.all (matchesKey derive c)

variable {p : Population} {derive : Derive} {xs : List (Observation p)}
  {c : Credentials} {k : Seed} {x : Input} {a : Material} {i j : Nat}

theorem direct (empty : c.files = []) (valid : Admitted derive x k) (sent : Supplied c x) :
    x.file = none ∧ x.direct = c.privateKey ∧ selected derive c = some k := by
  rcases valid with ⟨nz,⟨file,s,src,form⟩ | ⟨_,lf,file⟩⟩
  · have eq : c.privateKey = some s := (sent.1 s src).resolve_right (by simp [empty])
    exact ⟨file,src.trans eq.symm,Option.bind_eq_some_iff.mpr
      ⟨s,eq,InlineAdmission.read_iff.mpr ⟨nz,form⟩⟩⟩
  · obtain ⟨inputs,ok,hit⟩ := sent.2 _ file
    rw [empty] at ok
    cases inputs with
    | nil => contradiction
    | cons b rest => simp [List.mapM_cons,Option.bind_eq_some_iff] at ok

theorem supplied_iff (empty : c.files = []) :
    SuppliedKey derive c k ↔ selected derive c = some k := by
  constructor
  · rintro ⟨raw,admitted,sent⟩
    exact (direct empty admitted sent).2.2
  · intro ok
    obtain ⟨s,src,parsed⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨nz,shape⟩ := InlineAdmission.read_iff.mp parsed
    exact ⟨⟨some s,none,derive k⟩,⟨nz,.inl ⟨rfl,s,rfl,shape⟩⟩,by simp [Supplied,src]⟩

theorem browser_iff (empty : c.files = []) (chosen : Chosen a k) :
    (∃ x, load derive x = some a ∧ Supplied c x) ↔
      a.file = none ∧ selected derive c = some k := by
  constructor
  · rintro ⟨x,loaded,sent⟩
    obtain ⟨file,_,key⟩ := direct empty (InlineSource.loaded.mp ⟨_,loaded,chosen⟩) sent
    refine ⟨?_,key⟩
    unfold load at loaded
    rw [file] at loaded
    split at loaded
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp loaded
      rfl
    · contradiction
    · contradiction
  · rintro ⟨noFile,key⟩
    obtain ⟨s,src,parsed⟩ := Option.bind_eq_some_iff.mp key
    rcases chosen with ⟨v,read,_,rfl⟩ | ⟨_,_,b,conflict⟩
    · refine ⟨⟨some s,none,a.publicKey⟩,?_,by simp [Supplied,src]⟩
      have good : InlineSource.validated derive s = some v := InlineSource.validated_iff.mpr parsed
      cases a
      simp_all [load]
    · rw [noFile] at conflict
      contradiction

theorem check_iff (same : Stable xs) :
    check derive c xs = true ↔ c.files = [] ∧ Provided derive c xs := by
  rw [check,Bool.and_eq_true,List.isEmpty_iff,List.all_eq_true]
  apply and_congr_right
  intro empty
  apply forall_congr'
  intro item
  apply forall_congr'
  intro hit
  cases item with
  | browser i d a =>
    simpa only [matchesKey,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq,
      InlineEnrollment.present] using (browser_iff (derive := derive) empty (same i d a hit)).symm
  | other | detached =>
    all_goals simp only [matchesKey,beq_iff_eq,InlineEnrollment.present,supplied_iff empty]
  | key | password => simp [matchesKey,InlineEnrollment.present]

theorem used (ok : check derive c xs = true) (use : Uses (xs.map event) i) :
    selected derive c = some (p.secret i) := by
  rw [check,Bool.and_eq_true,List.all_eq_true] at ok
  rcases use with ⟨e,hit⟩ | ⟨d,hit⟩
  all_goals
    obtain ⟨o,mem,eq⟩ := List.mem_map.mp hit
    have good := ok.2 o mem
    cases o <;> simp only [event] at eq <;> cases eq
    all_goals
      simp only [matchesKey,Bool.and_eq_true,beq_iff_eq] at good
      first | exact good | exact good.2

theorem distinct (one : Uses (xs.map event) i) (two : Uses (xs.map event) j)
    (different : p.secret i ≠ p.secret j) : check derive c xs = false := by
  exact Bool.eq_false_iff.mpr fun ok =>
    different (Option.some.inj ((used ok one).symm.trans (used ok two)))

end SoraSwap.InlineAccount
