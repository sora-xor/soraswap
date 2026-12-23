/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostAgreement

/-! Assemble host inputs from observations and invocation origins.
No caller-supplied decoder is part of the input. Pair every observation
with exactly one concrete reader at the corresponding guest cut. -/
namespace SoraSwap.CodeC10HostBuild
open CodeC10PrincipalBatch (Policy scan prepare)
open CodeC10PrincipalTree (collect)
open CodeC10PrincipalValue (context)
open CodeC10HostQueue (Origin Input)
open CodeC10ChildJournal (Observation)
open CodeC10HostAgreement (checkAll)
open CodeC10HostBatch (prepared)
open CodeC10GuestQueue (Settings settings)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10GuestIsolation (Same Children)
open AssetInstruction (Resolution)
open IdSyntax (Profile)

structure Sample where
  event : Observation
  origin : Origin

variable {n : Nat}

def sample (i : Input n) : Sample := ⟨i.event,i.origin⟩

def attach : List Sample → List (Settings n) → Option (List (Input n))
  | [],[] => some []
  | a::as',d::ds => do
    guard (d.origin = a.origin)
    return ⟨a.event,d.decoder,a.origin⟩ :: (← attach as' ds)
  | _,_ => none

def readers (p : Profile) (chain : UInt16) (ρ : Resolution n)
    (fuel : Nat) (j : Invocation) (ts : List Tree) (ms : List Policy) (cs : List Sample) :=
  (collect fuel j ts).bind fun us => prepare (context p chain ρ) us ms (cs.map Sample.origin)

def build (p : Profile) (chain : UInt16) (ρ : Resolution n)
    (fuel : Nat) (j : Invocation) (ts : List Tree) (ms : List Policy) (cs : List Sample) := do
  let ds ← readers p chain ρ fuel j ts ms cs
  let xs ← attach cs ds
  guard (checkAll ρ xs)
  return xs

variable {p : Profile} {chain : UInt16} {ρ : Resolution n} {fuel : Nat}
    {j k : Invocation} {ts us : List Tree} {ms : List Policy} {cs : List Sample}
    {ds : List (Settings n)} {xs : List (Input n)}

theorem restore (xs : List (Input n)) : attach (xs.map sample) (xs.map settings) = some xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [attach,sample,settings,ih,guard]

theorem attached : attach cs ds = some xs ↔ xs.map sample = cs ∧ xs.map settings = ds := by
  refine ⟨fun h => ?_,fun ⟨a,b⟩ => by rw [← a,← b,restore]⟩
  induction cs generalizing xs ds with
  | nil =>
    cases ds <;> try contradiction
    cases Option.some.inj h
    exact ⟨rfl,rfl⟩
  | cons a cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      simp only [attach,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨_,same,tail,done,rfl⟩ := h
      simp [guard] at same
      obtain ⟨front,back⟩ := ih done
      simp [front,back,sample,settings,same.symm] <;> simp [same]

theorem scanned :
    readers p chain ρ fuel j ts ms (xs.map sample) = scan (context p chain ρ) fuel j ts ms xs := by
  simp only [readers,scan,List.map_map]
  rfl

theorem built :
    build p chain ρ fuel j ts ms cs = some xs ↔
    xs.map sample = cs ∧ scan (context p chain ρ) fuel j ts ms xs = some (xs.map settings) ∧
    checkAll ρ xs = true := by
  simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  constructor
  · rintro ⟨ds,got,items,linked,_,ok,rfl⟩
    obtain ⟨rfl,rfl⟩ := attached.mp linked
    exact ⟨rfl,scanned.symm.trans got,by simpa [guard] using ok⟩
  · rintro ⟨rfl,got,ok⟩
    exact ⟨_,scanned.trans got,_,restore xs,(),by simp [guard,ok],rfl⟩

theorem preparedInputs (ok : build p chain ρ fuel j ts ms cs = some xs) :
    prepared ρ xs :=
  CodeC10HostAgreement.preparedAll (built.mp ok).2.2

theorem events (ok : build p chain ρ fuel j ts ms cs = some xs) :
    xs.map Input.event = cs.map Sample.event := by
  rw [← (built.mp ok).1,List.map_map]; rfl

theorem origins (ok : build p chain ρ fuel j ts ms cs = some xs) :
    xs.map Input.origin = cs.map Sample.origin := by
  rw [← (built.mp ok).1,List.map_map]; rfl

theorem isolated (same : Same j k) (rest : Children ts us) :
    build p chain ρ fuel j ts ms cs = build p chain ρ fuel k us ms cs := by
  apply Option.ext
  intro xs
  rw [built,built,CodeC10PrincipalBatch.isolated same rest]

end SoraSwap.CodeC10HostBuild
