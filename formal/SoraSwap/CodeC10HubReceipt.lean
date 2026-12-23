/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubHistory
import SoraSwap.CodeC10HubProtection
import SoraSwap.CodeC10HubReturn

/-! Join the posted history, exact C10 output quantity, authenticated
transition and disclosure checks. No amount, actor, grant, operation
list or ledger is supplied separately from the invocation. -/
namespace SoraSwap.CodeC10HubReceipt
open CodeC10HubTransition (Evidence Roots Trusted verify roots)
open CodeC10HubBook (Access)
open CodeC10HubHistory (Entry Line)
open CodeC10HubQuote (Quote Posted closing)
open CodeC10HubProtection (screen Safe Private)
open CodeC10HubReturn (result Returned)
open CodeC10ReturnAccess (Source)
open CodeC10IntervalOutput (signed)
open CodeC10Exposure (Run ops)
open CodeC10GuestCalls (Invocation)
open CodeC10HostFrame (Word)
open StateCell (Codec)
open StatePoint (Store)
open AssetIntent (Ticket)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open MultiSigner (invocations ledger)

variable {n : Nat} {j : Invocation} {r : Run n Word} {ps : Evidence}
    {c : Codec} {s : Source} {forms : Codecs} {t : Ticket} {raw : Bytes}
    {a : Access n} {b e : Store} {auth : Ledger.Admit n}

def line (r : Run n Word) (ps : Evidence) (a : Access n) (t : Ticket) (auth : Ledger.Admit n)
    (q : Nat) : Line n := ⟨t,a,r.d.resolve,r.d.users,auth,ps,ops r,q⟩

def confirm (c : Codec) (s : Source) (j : Invocation) (r : Run n Word)
    (ds : Roots) (ps : Evidence) (a : Access n) (forms : Codecs) (raw : Bytes) : Bool :=
  match signed r,invocations r.xs,result c s j with
  | some (t,_),[call],some q =>
    decide (j.source.name = t.root ∧ j.image.file.owner = t.contract) &&
      (verify c ds ps a r.d.resolve r.d.users t call.auth r.s (ops r) q).isSome &&
      screen c forms t ps raw
  | _,_,_ => false

structure Attached (c : Codec) (s : Source) (j : Invocation) (r : Run n Word)
    (b e : Store) (ps : Evidence) (a : Access n) (forms : Codecs) (t : Ticket)
    (auth : Ledger.Admit n) (raw : Bytes) (q : Nat) (x : Quote n) : Prop where
  origin : j.source.name = t.root ∧ j.image.file.owner = t.contract
  output : Returned c s j q
  entry : Entry c t.address (line r ps a t auth q) b e r.s (ledger r.s r.xs) x
  posted : Posted x r.s (ledger r.s r.xs) (closing x)
  privateFields : Private c forms t ps raw
  opening : Safe t.address b raw
  final : Safe t.address e raw

theorem attached {vs : AssetValues.Values} {call : AssetTrace.Invocation n}
    (trust : Trusted b e ps) (request : signed r = some (t,vs))
    (single : invocations r.xs = [call])
    (paid : Ledger.run call.auth r.s (ops r) = some (ledger r.s r.xs))
    (ok : confirm c s j r (roots b e) ps a forms raw = true) :
    ∃ q x, Attached c s j r b e ps a forms t call.auth raw q x := by
  rw [confirm,request,single] at ok
  cases ret : result c s j with
  | none => rw [ret] at ok; contradiction
  | some q =>
    simp only [ret,Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists,
      CodeC10HubProtection.screened] at ok
    obtain ⟨⟨name,x,checked⟩,secret⟩ := ok
    have row := CodeC10HubHistory.entry (u := line r ps a t call.auth q) trust rfl checked paid
    exact ⟨q,x,name,CodeC10HubReturn.returned ret,row,row.posted,secret,
      CodeC10HubProtection.recordsSafe secret row.state.initial (.inl rfl),
      CodeC10HubProtection.recordsSafe secret row.state.final (.inr rfl)⟩

end SoraSwap.CodeC10HubReceipt
