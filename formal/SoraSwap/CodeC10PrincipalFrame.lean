/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalValue

/-! The four C10 asset ABI windows. Check implicit register probes even
on the scalar words. The only supported transfer scope is global. -/
namespace SoraSwap.CodeC10PrincipalFrame
open CodeC10HostFrame (Word Bank Decoder Value Request decode visible)
open CodeC10PrincipalValue (Context read Recorded recorded)
open CodeC10CallInspect (Outside Bounds probe Safe)
open CodeC10GuestQueue (Window Settings)
open CodeC10GuestConfidentiality (Access slots)
open CodeC10MemoryPort (Space Same)
open CodeC10HostQueue (Origin)
open CodeC10ReturnAccess (Target)
open CodeC10Image (File)
open Ledger (Action)

structure Frame where
  file : File
  heap : Nat
  target : Target
  space : Space

def bounds (a : Frame) : Bounds := ⟨a.file.size-48,a.target.stackTop⟩

variable {n : Nat}

def decoder (c : Context n) (a : Frame) (b : Bank) : Decoder n :=
  ⟨fun i => decide (i ∉ a.target.tags) &&
    probe (bounds a) a.target.labels a.space (b i).toNat,
   read c a.file a.heap a.target.labels a.space⟩

def issue (c : Context n) (a : Frame) (w : Window) :=
  decode (decoder c a w.regs) w.id w.regs

def inputs (a : Frame) (w : Window) :=
  ∀ i ∈ slots w.id, i ∉ a.target.tags ∧
    Safe (bounds a) a.target.labels a.space (w.regs i).toNat

def field (c : Context n) (a : Frame) (b : Bank) (i : Nat) (z : Value n) :=
  Recorded c a.file a.heap a.target.labels a.space (b i) z

def fields (c : Context n) (a : Frame) (w : Window) (r : Request n) :=
  let f := field c a w.regs
  let asset := Value.asset r.op.asset
  r.dataspace = none ∧
  match r.op.action with
  | .registerOnce => w.id = 0x20 ∧ f 10 asset ∧ f 11 (.blob "SALE") ∧
      w.regs 12 = 29 ∧ w.regs 13 = 1 ∧ ∃ d, r.home = some d ∧ f 14 (.domain d)
  | .mint i q => w.id = 0x22 ∧ r.home = none ∧ f 10 (.account i) ∧ f 11 asset ∧ f 12 (.amount q)
  | .burn i q => w.id = 0x23 ∧ r.home = none ∧ f 10 (.account i) ∧ f 11 asset ∧ f 12 (.amount q)
  | .transfer i j q => w.id = 0x2c ∧ r.home = none ∧ f 10 (.account i) ∧ f 11 (.account j) ∧
      f 12 asset ∧ f 13 (.amount q) ∧ w.regs 14 = 0

variable {a : Frame} {w : Window} {c : Context n} {r : Request n} {b : Bank}
    {j q : Nat} {i : Fin n} {d : String} {x : Word} {u : Space}

theorem permitted (ok : visible (decoder c a w.regs) w.id) : inputs a w := by
  have all : ∀ i ∈ slots w.id, (decoder c a w.regs).readable i := by
    unfold slots
    unfold visible at ok
    split <;> rename_i eq <;> simp [eq,and_assoc] at ok ⊢ <;> exact ok
  intro i mem
  obtain ⟨tag,clear⟩ := Bool.and_eq_true_iff.mp (all i mem)
  exact ⟨of_decide_eq_true tag,CodeC10CallInspect.safe clear⟩

theorem account (ok : (decoder c a b).account x = some i) :
    Recorded c a.file a.heap a.target.labels a.space x (.account i) := by
  obtain ⟨z,got,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  cases Option.some.inj eq
  exact recorded got

theorem asset (ok : (decoder c a b).asset x = some j) :
    Recorded c a.file a.heap a.target.labels a.space x (.asset j) := by
  obtain ⟨z,got,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  cases Option.some.inj eq
  exact recorded got

theorem amount (ok : (decoder c a b).amount x = some q) :
    Recorded c a.file a.heap a.target.labels a.space x (.amount q) := by
  obtain ⟨z,got,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  cases Option.some.inj eq
  exact recorded got

theorem registration (ok : (decoder c a b).registration b = some d) :
    field c a b 11 (.blob "SALE") ∧ b 12 = 29 ∧ b 13 = 1 ∧ field c a b 14 (.domain d) := by
  obtain ⟨z,got,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  obtain ⟨_,fixed,after⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at fixed
  obtain ⟨rfl,spec,once⟩ := fixed
  obtain ⟨v,home,next⟩ := Option.bind_eq_some_iff.mp after
  cases v <;> try contradiction
  cases Option.some.inj next
  exact ⟨recorded got,spec,once,recorded home⟩

theorem null {ds} (ok : (decoder c a b).space x = some ds) : x = 0 ∧ ds = none := by
  unfold Decoder.space at ok
  split at ok
  · exact ⟨by assumption,(Option.some.inj ok).symm⟩
  obtain ⟨z,got,tail⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  obtain ⟨_,_,_,_,_,raw,_,_,_,typed⟩ := recorded got
  cases typed

theorem accepted (ok : issue c a w = some r) : inputs a w ∧ fields c a w r := by
  simp only [issue,decode,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,seen,rest⟩ := ok
  simp [guard] at seen
  refine ⟨permitted seen,?_⟩
  split at rest <;> rename_i id <;> try contradiction
  all_goals simp only [Option.bind_eq_some_iff,pure,Option.some.injEq] at rest
  · obtain ⟨coin,got,dom,reg,rfl⟩ := rest
    obtain ⟨sale,spec,once,home⟩ := registration reg
    exact ⟨rfl,id,asset got,sale,spec,once,dom,rfl,home⟩
  · obtain ⟨user,who,coin,got,qty,num,rfl⟩ := rest
    exact ⟨rfl,id,rfl,account who,asset got,amount num⟩
  · obtain ⟨user,who,coin,got,qty,num,rfl⟩ := rest
    exact ⟨rfl,id,rfl,account who,asset got,amount num⟩
  · obtain ⟨src,fromId,dst,toId,coin,got,qty,num,space,whereAt,rfl⟩ := rest
    exact ⟨(null whereAt).2,id,rfl,account fromId,account toId,asset got,amount num,(null whereAt).1⟩

def settings (c : Context n) (a : Frame) (w : Window) (o : Origin) : Settings n :=
  ⟨decoder c a w.regs,o⟩

theorem privateAccess (o : Origin) (same : Outside a.target.labels a.space u) :
    Access w (settings c a w o) (settings c {a with space := u} w o) := by
  refine ⟨fun i _ => ?_,fun i _ => congrFun (CodeC10PrincipalValue.hidden same) _,rfl⟩
  have eq : probe (bounds a) a.target.labels a.space (w.regs i).toNat =
      probe (bounds a) a.target.labels u (w.regs i).toNat :=
    Bool.eq_iff_iff.mpr
      ⟨fun ok => CodeC10CallInspect.probe_eq same.frames ok (fun _ pub => same.on pub),
       fun ok => CodeC10CallInspect.probe_eq same.frames.symm ok (fun _ pub => same.symm.on pub)⟩
  simp only [settings,decoder,eq]
  rfl

theorem insensitive (same : Outside a.target.labels a.space u) :
    issue c a w = issue c {a with space := u} w :=
  CodeC10GuestConfidentiality.interpreted (privateAccess ⟨0,none,none⟩ same)

theorem stale (same : Same a.space u) :
    decoder c a b = decoder c {a with space := u} b := by
  have eq (i : Nat) : probe (bounds a) a.target.labels a.space (b i).toNat =
      probe (bounds a) a.target.labels u (b i).toNat :=
    Bool.eq_iff_iff.mpr
      ⟨fun ok => CodeC10CallInspect.probe_eq same.frames ok
          (fun r _ => CodeC10CallInspect.exposed same r),
       fun ok => CodeC10CallInspect.probe_eq same.frames.symm ok
          (fun r _ => CodeC10CallInspect.exposed (CodeC10MemoryPort.symm same) r)⟩
  simp only [decoder,eq,CodeC10PrincipalValue.stale same]
  rfl

end SoraSwap.CodeC10PrincipalFrame
