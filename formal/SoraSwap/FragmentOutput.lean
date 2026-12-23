/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentWindows
import SoraSwap.CodeC10IntervalOutput

/-! Extend the response policy to unordered pieces from several releases.
Resolve the targets from the signed request and all completed children.
Use the previous response proof to tie the targets to guest memory. -/
namespace SoraSwap.FragmentOutput
open CodeC10ArgumentOutput (patterns representations Field)
open CodeC10DeliveryOutput (Internal needles)
open CodeC10DeliveryPacket (collect Completed)
open CodeC10IntervalOutput (signed restored gather Protected child)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open IdSyntax (Profile)
open AssetIntent (Ticket)

def views (xs : List Bytes) := xs ++ xs.map OutputEscapes.decode

theorem includes {x : Bytes} {xs : List Bytes} (h : x ∈ xs) :
    x ∈ views xs ∧ OutputEscapes.decode x ∈ views xs :=
  ⟨List.mem_append_left _ h,List.mem_append_right _ (List.mem_map_of_mem h)⟩

variable {n : Nat} {p : Profile} {d : UInt16} {c : Codecs} {j : Invocation}
    {r : Run n Word} {ts : List Tree} {t : Ticket} {cred : ClientEcho.Credentials}
    {idle : List Nat} {texts keys : List String} {front back raw : Bytes}
    {extra : List Bytes} {fuel k width : Nat}

def check (p : Profile) (d : UInt16) (c : Codecs) (r : Run n Word) (ts : List Tree)
    (fuel : Nat) (keys : List String) (raw : Bytes) (extra : List Bytes) (k width : Nat) :=
  decide (0 < k ∧ 0 < width) &&
    (signed r).any fun pair => (patterns p d c pair.2 keys).any fun fields =>
      (gather p fuel ts).any fun children =>
        (fields ++ children.flatMap (needles p d c)).all
          (FragmentWindows.check (views (raw :: extra)) k width)

structure Safe (p : Profile) (d : UInt16) (c : Codecs) (j : Invocation) (r : Run n Word)
    (ts : List Tree) (t : Ticket) (keys : List String) (raw : Bytes) (extra : List Bytes)
    (k width : Nat) : Prop where
  positive : 0 < k ∧ 0 < width
  arguments : ∃ vs, CodeC10ArgumentOutput.read p d j r = some (t,vs) ∧
    AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ key ∈ keys, ∃ v wire, Field p d j t vs key v wire ∧
      ∀ word ∈ representations c v wire, FragmentWindows.Safe (views (raw :: extra)) k width word
  children : ∀ u, Internal u ts → ∃ ks rows, CodeC10DeliverySchema.plan u.source.name = some ks ∧
    collect p u ks = some rows ∧ Completed p u ks rows ∧
    ∀ w ∈ rows, ∀ word ∈ needles p d c w, FragmentWindows.Safe (views (raw :: extra)) k width word

theorem safe (bound : Protected p d j r ts t c cred idle texts keys front back raw)
    (pass : check p d c r ts fuel keys raw extra k width = true) :
    Safe p d c j r ts t keys raw extra k width := by
  obtain ⟨vs,lookup,typed,prior⟩ := bound.arguments
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,restored lookup typed,Option.any_some,
    Option.any_eq_true,List.all_eq_true,FragmentWindows.check_iff] at pass
  obtain ⟨pos,fields,named,children,got,ok⟩ := pass
  refine ⟨pos,⟨vs,lookup,typed,?_⟩,?_⟩
  · intro key hit
    obtain ⟨v,wire,field,_⟩ := prior key hit
    obtain ⟨other,b,atKey,_,enc,covered⟩ := CodeC10ArgumentOutput.selected named hit
    cases Option.some.inj (atKey.symm.trans field.1)
    cases Option.some.inj (enc.symm.trans field.2.2.2.2.1.stored)
    exact ⟨_,_,field,fun word mem => ok word (List.mem_append_left _ (covered word mem))⟩
  · intro u hit
    obtain ⟨ks,results,chosen,collected,completed,all⟩ := child got hit
    exact ⟨ks,results,chosen,collected,completed,fun w mem word h =>
      ok word (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,all w mem,h⟩))⟩

end SoraSwap.FragmentOutput
