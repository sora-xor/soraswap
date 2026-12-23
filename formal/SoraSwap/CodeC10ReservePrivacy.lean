/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReserveFunding
import SoraSwap.CodeC10PriceDebit

/-!
Additional release condition for cover funding. Derive the protected
records, fields and canonical texts from the checked transfer. The
caller cannot opt out of the amount or either account by choosing
an empty list of response fields.
-/
namespace SoraSwap.CodeC10ReservePrivacy
open CodeC10ReservePacket (Packet)
open CodeC10ReserveStore (accountPath assetPath accountValue assetValue)
open CodeC10IntervalOutput (Hidden hidden signed)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open CodeC10PriceDebit (Reading)
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentOutput (clear)
open CodeC10Intervals (starts)
open CodeC10ReserveFunding (check)
open IdSyntax (Profile)
open AssetIntent (Ticket)
open StatePoint (Proof)
open SigningFiles (Bytes)
open ResponseTokens (Codecs forms)
open AssetValues (Values)

def fields (t : Ticket) (p : Packet) : List Bytes :=
  [accountPath t,assetPath t,accountValue p,assetValue p,p.source,p.destination,p.asset,p.amount]

def names (f : Profile) (d : UInt16) (p : Packet) : Option (List String) := do
  let src ← IdentifierFrame.parse f p.source
  let dst ← IdentifierFrame.parse f p.destination
  let a ← IdentifierFrame.parse f p.asset
  return [Identifier.text d src,Identifier.text d dst,Identifier.text d a]

def texts (c : Codecs) (vs : Values) (ids : List String) :=
  (((ids ++ vs.map (fun v => v.2.text)).flatMap (forms c)).filter
    (fun s => !s.isEmpty)).map ClientEcho.utf8

def screen (f : Profile) (d : UInt16) (c : Codecs) (t : Ticket) (vs : Values)
    (p : Packet) (raw : Bytes) : Bool :=
  match names f d p with
  | some ids => starts (clear (fields t p ++ texts c vs ids)) raw
  | none => false

def Private (f : Profile) (d : UInt16) (c : Codecs) (t : Ticket) (vs : Values)
    (p : Packet) (raw : Bytes) :=
  Hidden (fields t p) raw ∧ ∃ ids, names f d p = some ids ∧ Hidden (texts c vs ids) raw

variable {n : Nat} {f : Profile} {d : UInt16} {j : Invocation} {r : Run n Word}
  {t : Ticket} {vs : Values} {p : Packet} {ms : List Reading} {root : StateRoot.Word}
  {ps : List Proof} {c : Codecs} {raw : Bytes}

theorem screened : screen f d c t vs p raw = true ↔ Private f d c t vs p raw := by
  unfold screen Private
  cases h : names f d p with
  | none => simp
  | some ids =>
    simp only [hidden,Option.some.injEq]
    exact ⟨fun a => ⟨fun k mem => a k (List.mem_append_left _ mem),
      ⟨ids,rfl,fun k mem => a k (List.mem_append_right _ mem)⟩⟩,fun ⟨l,_,rfl,r⟩ k mem =>
      (List.mem_append.mp mem).elim (l k) (r k)⟩

def permit (f : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (ms : List Reading) (root : StateRoot.Word) (ps : List Proof) (c : Codecs) (raw : Bytes) :=
  match ms with
  | [m] =>
    match signed r,check f d j r m.policy root ps with
    | some (t,vs),some p => screen f d c t vs p raw
    | _,_ => false
  | _ => false

set_option maxHeartbeats 1400000 in
theorem permitted :
    permit f d j r ms root ps c raw = true ↔
    ∃ m t vs p, ms = [m] ∧ signed r = some (t,vs) ∧
      check f d j r m.policy root ps = some p ∧ Private f d c t vs p raw := by
  constructor
  · rcases ms with _|⟨m,_|⟨other,rest⟩⟩
    · simp [permit]
    · intro ok
      unfold permit at ok
      cases h : signed r with
      | none => simp only [h] at ok; contradiction
      | some pair =>
        obtain ⟨tag,vals⟩ := pair
        cases k : check f d j r m.policy root ps with
        | none => simp only [h,k] at ok; contradiction
        | some pack =>
          simp only [h,k] at ok
          exact ⟨m,tag,vals,pack,rfl,rfl,k,screened.mp ok⟩
    · simp [permit]
  · rintro ⟨m,t,vs,p,rfl,h,k,privacy⟩
    simp only [permit,h,k,screened.mpr privacy]

end SoraSwap.CodeC10ReservePrivacy
