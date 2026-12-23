/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMap
import SoraSwap.CodeC10FrameReader
import SoraSwap.CodeC10GuestPrivacy

/-! Intersect ordinary permissions with active frame permissions. A
host copy checks one whole range. Individual byte probes are a distinct
interface and cannot authorize a bulk transfer across a boundary. -/
namespace SoraSwap.CodeC10OwnerPort
open CodeC10OwnerMap (Map Valid allow)
open CodeC10MemoryPort (Space ReadPort single fetch)
open CodeC10MemoryView (Slot Frames legal)
open CodeC10Region (Memory Region inside)
open CodeC10FrameLedger (Sound)
open CodeC10FrameAccess (Frame)
open CodeC10FrameReader (read view)
open CodeC10WordMemory (window valid load effective)
open CodeC10Guest (State Context current reply)
open CodeC10GuestISA (Action Reply eval)
open CodeC10BytePC (Word)
open CodeC10Bitmap (Byte)

def mask (x : Map) (port : ReadPort) : ReadPort := fun a =>
  if allow x ⟨a,a+1⟩ false then port a else none

def byte (x : Map) (p : Space) := mask x (single p)

def word (x : Map) (p : Space) (a : Nat) :=
  if allow x (window a) false then fetch p a else none

def copy (x : Map) (p : Space) (r : Region) : Option (List Byte) := do
  let s::fs := p.frames | none
  guard (allow x r false && legal s fs r true false)
  return (List.range (r.stop-r.start)).map fun i => p.mem (r.start+i)

def guarded (x : Map) (c : Context) : Context :=
  {c with host := fun n id b port => c.host n id b (mask x port)}

def Limited (x : Map) (c : Context) :=
  ∀ n id b port, c.host n id b (mask x port) = c.host n id b port

def respond (x : Map) (c : Context) (s : State) :=
  eval (current s) (word x s.space) (fun id => c.host s.ordinal id (current s) (byte x s.space))

def admitted (x : Map) (s : State) : Action → Bool
  | .load _ base disp => allow x (window (effective (current s) base disp)) false
  | _ => true

variable {x : Map} {p q : Space} {d : Frame} {m : Memory} {top a i : Nat}
  {r : Region} {w : Word} {v : Byte} {bs : List Byte} {s u : State}
  {c : Context} {act : Action} {res : Reply}

theorem masked (x : Map) (port : ReadPort) : mask x (mask x port) = mask x port := by
  funext i
  unfold mask
  split <;> simp_all

theorem limited (x : Map) (c : Context) : Limited x (guarded x c) := by
  intro n id b port
  simp only [guarded,masked]

theorem byte_iff : byte x p a = some v ↔ allow x ⟨a,a+1⟩ false ∧ single p a = some v := by
  unfold byte mask
  split <;> simp_all

theorem word_iff : word x p a = some w ↔ allow x (window a) false ∧ fetch p a = some w := by
  unfold word
  split <;> simp_all

theorem loaded (ok : word x p a = some w) :
    valid a ∧ allow x (window a) false ∧ w = load p.mem a ∧
      ∃ s fs, p.frames = s::fs ∧ legal s fs (window a) true false := by
  obtain ⟨permitted,go⟩ := word_iff.mp ok
  unfold fetch at go
  split at go
  · contradiction
  · rename_i s fs h
    split at go
    · rename_i test
      exact ⟨test.1,permitted,(Option.some.inj go).symm,s,fs,h,test.2⟩
    · contradiction

theorem copied : copy x p r = some bs ↔ ∃ s fs, p.frames = s::fs ∧
    allow x r false ∧ legal s fs r true false ∧
    bs = (List.range (r.stop-r.start)).map (fun i => p.mem (r.start+i)) := by
  cases eq : p.frames with
  | nil => simp [copy,eq]
  | cons s fs =>
    simp [copy,eq,guard,and_assoc]
    split
    · rename_i h
      simp only [h,Option.bind_some,Option.some.injEq,true_and]
      exact eq_comm
    · rename_i h
      exact ⟨fun bad => by contradiction,fun bad => (h ⟨bad.1,bad.2.1⟩).elim⟩

theorem source (ok : Sound top d m p) (go : copy x p r = some bs) (hit : i < bs.length) :
    i < r.stop-r.start ∧ read m p (r.start+i) = bs[i]? := by
  rcases p with ⟨slots,mem⟩
  obtain ⟨s,fs,h,_,permitted,rfl⟩ := copied.mp go
  dsimp only at h
  subst slots
  simp only [List.length_map,List.length_range] at hit
  refine ⟨hit,?_⟩
  have within : inside r (r.start+i) := by simp [inside]; omega
  rw [CodeC10FrameReader.allowed ok permitted within]
  simp [hit]

theorem views (ok : Sound top d m p) :
    byte x (view m p) = byte x p ∧ word x (view m p) = word x p ∧
    copy x (view m p) = copy x p := by
  obtain ⟨one,many⟩ := CodeC10FrameReader.views ok
  refine ⟨congrArg (mask x) one,by simp only [funext_iff,word,many,implies_true],?_⟩
  funext range
  rcases p with ⟨_|⟨s,fs⟩,mem⟩
  · rfl
  simp only [copy,view,guard,bind,pure]
  split
  · rename_i test
    have h := (Bool.and_eq_true_iff.mp test).2
    simp only [Option.bind_some]
    apply congrArg some
    apply List.map_congr_left
    intro i hit
    have lt := List.mem_range.mp hit
    exact CodeC10FrameReader.equal ok h _ (by simp [inside]; omega)
  · rfl

theorem response (x : Map) (c : Context) (s : State) (act : Action) :
    respond x c s act = if admitted x s act then reply (guarded x c) s act else none := by
  cases act with
  | load dst base disp =>
    simp only [respond,reply,eval,word,admitted]
    split <;> simp_all
  | _ => rfl

theorem limitedReply (safe : Limited x c) (s : State) (act : Action) :
    respond x c s act = if admitted x s act then reply c s act else none := by
  rw [response]
  unfold Limited at safe
  simp only [reply,guarded,safe]

theorem same (eq : CodeC10GuestPrivacy.Same s u) :
    respond x c s = respond x c u := by
  funext a
  have test : admitted x s a = admitted x u a := by
    cases a <;> simp only [admitted,CodeC10GuestPrivacy.bank eq]
  rw [response,response,test,CodeC10GuestPrivacy.responses eq]

end SoraSwap.CodeC10OwnerPort
