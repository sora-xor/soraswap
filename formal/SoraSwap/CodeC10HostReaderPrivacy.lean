/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HostBuild

/-! Changes confined to marked bytes at principal service cuts leave
the entire host decoder unchanged. This includes implicit probes of
registers and typed reads of addresses outside the service window.

For the builder, compare the same observations, origins and policies.
The executions must have matching visit order and cut availability.
No successful decoding, agreement or attachment is assumed. -/
namespace SoraSwap.CodeC10HostReaderPrivacy
open CodeC10CallInspect (Outside probe probe_eq)
open CodeC10MemoryPort (Space)
open CodeC10PrincipalValue (Context)
open CodeC10PrincipalFrame (Frame bounds decoder settings)
open CodeC10HostFrame (Bank)
open CodeC10HostAgreement (check)
open CodeC10ChildJournal (Observation)
open CodePublicFrame (Reader)
open CodeC10PrincipalTree (Visit collect)
open CodeC10PrincipalBatch (Policy frame atCut prepare)
open CodeC10DeliveryPacket (state)
open CodeC10HostQueue (Origin Input)
open CodeC10HostBuild (Sample readers build)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10Guest (top)
open AssetInstruction (Resolution)
open IdSyntax (Profile)

variable {n : Nat} {c : Context n} {a : Frame} {b : Bank} {u : Space}
    {r : Reader n} {e : Observation}

theorem decoder_eq (same : Outside a.target.labels a.space u) :
    decoder c a b = decoder c {a with space := u} b := by
  have probes (i : Nat) : probe (bounds a) a.target.labels a.space (b i).toNat =
      probe (bounds a) a.target.labels u (b i).toNat :=
    Bool.eq_iff_iff.mpr
      ⟨fun ok => probe_eq same.frames ok (fun _ pub => same.on pub),
       fun ok => probe_eq same.frames.symm ok (fun _ pub => same.symm.on pub)⟩
  simp only [decoder,probes,CodeC10PrincipalValue.hidden same]
  rfl

theorem check_eq (same : Outside a.target.labels a.space u) :
    check (decoder c a b) r e = check (decoder c {a with space := u} b) r e := by
  rw [decoder_eq same]

/-- Hold the register window and bounds used by the reader fixed.
At the cut, the two replays either both fail or agree off the labels. -/
structure Paired (m : Policy) (v w : Visit) : Prop where
  window : v.window = w.window
  file : v.guest.image.file = w.guest.image.file
  stack : top v.guest.ctx.gas = top w.guest.ctx.gas
  memory : Option.Rel (fun x y => Outside m.labels x.space y.space)
    (state v.guest v.event.cut) (state w.guest w.event.cut)

/-- Use the policy at the matching occurrence, including repeated sites.
A missing or extra policy is rejected equally on both sides. -/
def Parallel (ms : List Policy) (vs ws : List Visit) :=
  vs.length = ws.length ∧ ∀ (i : Nat) v w m, vs[i]? = some v → ws[i]? = some w →
    ms[i]? = some m → Paired m v w

variable {v w : Visit} {m : Policy} {o : Origin} {ms : List Policy}
    {vs ws : List Visit} {os : List Origin} {p : Profile} {chain : UInt16}
    {ρ : Resolution n} {fuel : Nat} {j k : Invocation} {ts us : List Tree} {cs : List Sample}

theorem cut_eq (same : Paired m v w) :
    atCut c v m o = atCut c w m o := by
  have memory := same.memory
  unfold atCut
  generalize state v.guest v.event.cut = left at memory ⊢
  generalize state w.guest w.event.cut = right at memory ⊢
  cases memory with
  | none => simp only [Option.map_none]
  | @some x y hidden =>
    simp only [Option.map_some,settings]
    rw [decoder_eq (a := frame v m x) (u := y.space) hidden]
    simp only [frame,same.file,same.stack,same.window]

theorem prepare_eq (same : Parallel ms vs ws) :
    prepare c vs ms os = prepare c ws ms os := by
  induction vs generalizing ws ms os with
  | nil =>
    have empty := List.length_eq_zero_iff.mp same.1.symm
    rw [empty]
  | cons v vs ih =>
    cases ws with
    | nil => simp [Parallel] at same
    | cons w ws =>
      cases ms with
      | nil => rfl
      | cons m ms =>
        cases os with
        | nil => rfl
        | cons o os =>
          have tail : Parallel ms vs ws :=
            ⟨Nat.succ.inj same.1,fun i x y z => same.2 (i+1) x y z⟩
          rw [prepare,prepare,cut_eq (same.2 0 v w m rfl rfl rfl),ih tail]

theorem readers_eq (same : Option.Rel (Parallel ms) (collect fuel j ts) (collect fuel k us)) :
    readers p chain ρ fuel j ts ms cs = readers p chain ρ fuel k us ms cs := by
  unfold readers
  generalize collect fuel j ts = left at same ⊢
  generalize collect fuel k us = right at same ⊢
  cases same with
  | none => rfl
  | some eq => exact prepare_eq eq

theorem build_eq (same : Option.Rel (Parallel ms) (collect fuel j ts) (collect fuel k us)) :
    build p chain ρ fuel j ts ms cs = build p chain ρ fuel k us ms cs := by
  rw [build,build,readers_eq same]

theorem outcomes (same : Option.Rel (Parallel ms) (collect fuel j ts) (collect fuel k us)) :
    (build p chain ρ fuel j ts ms cs = none ∧ build p chain ρ fuel k us ms cs = none) ∨
    ∃ xs, build p chain ρ fuel j ts ms cs = some xs ∧ build p chain ρ fuel k us ms cs = some xs ∧
      CodeC10HostBatch.prepared ρ xs ∧ xs.map Input.event = cs.map Sample.event ∧
      xs.map Input.origin = cs.map Sample.origin := by
  rw [← build_eq same]
  cases h : build p chain ρ fuel j ts ms cs with
  | none => exact .inl ⟨rfl,rfl⟩
  | some xs => exact .inr ⟨xs,rfl,rfl,CodeC10HostBuild.preparedInputs h,
      CodeC10HostBuild.events h,CodeC10HostBuild.origins h⟩

end SoraSwap.CodeC10HostReaderPrivacy
