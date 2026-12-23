/- SPDX-License-Identifier: Apache-2.0 -/
import NativeIntentFocus
import SoraSwap.SwapIntent

/-!
Use just the approvals potentially relevant to this closed receipt.
Reprice every DLMM swap among those approvals before allowing a record.
An unrelated malformed approval has no effect. The independent snapshot
can differ per ticket and must correspond to the intended pool state.
-/
namespace SoraSwap.NativeSwapIntent
open SwapIntent (Venue Route Priced Settlement instructions review)
open NativeIntentFocus (select)
open NativeDisclosure (Receipt Verification)
open AssetIntent (Ticket)
open Iroha (AccountId LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (capture verifier)
open NativeOwnerRules (Encoding owner)
open NativeSlice (rows)
open NativeCompact (Record produce inspect reconstruct)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Certified kinds AtSite Allowed)
open AssetABI (Signature Complete)
open AssetInstruction (Resolution Describes)
open AssetPermit (Approval Issued permits Uses)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {users : Directory} {s : Ledger.State n} {xs : List (Step p n)} {sigs : List Signature}
  {network : Bytes} {ρ : Resolution n} {book : List (Approval n)}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool} {m : Layout n}

variable {venue : Ticket → Venue n}

def audit (table : List Rule) (host : Bool) (cfg : Verification) (network : Bytes)
    (users : Directory) (sigs : List Signature) (ρ : Resolution n) (venue : Ticket → Venue n)
    (book : List (Approval n)) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n) : Option Record :=
  let kept := select x.notices book
  if kept.all (review network users sigs ρ venue) then
    produce table host cfg users (permits network users sigs ρ kept)
      chain enc protect m (NativeFocus.minimize x)
  else none

theorem independent {other : List (Approval n)} {x y : Receipt n} {host : Bool} {cfg : Verification}
    (history : NativeFocus.minimize x = NativeFocus.minimize y)
    (approvals : select x.notices book = select y.notices other) :
    audit table host cfg network users sigs ρ venue book chain enc protect m x =
      audit table host cfg network users sigs ρ venue other chain enc protect m y := by
  rw [audit,audit,history,approvals]

theorem accepted {x : Receipt n} {out : Record} {host : Bool} {cfg : Verification} :
    audit table host cfg network users sigs ρ venue book chain enc protect m x = some out ↔
    (select x.notices book).all (review network users sigs ρ venue) = true ∧
      produce table host cfg users (permits network users sigs ρ book)
        chain enc protect m x = some out := by
  simp only [audit,NativeIntentFocus.verified table sigs]
  split
  · rename_i h; rw [and_iff_right h]
  · rename_i h; simp only [h,false_and,reduceCtorEq]

def Position (table : List Rule) (sigs : List Signature) (network : Bytes) (users : Directory)
    (ρ : Resolution n) (venue : Ticket → Venue n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (pre : List LedgerEvent)
    (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last final k req, ∃ (approval : Approval n),
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    AssetPath.AtSite table x.inv first o last ∧ m.event o = e ∧
    pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations a)) ++
      first.map m.event ∧
    post.filter relevant = last.map m.event ++
      NativeScale.events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k,req) ∧ SpendAudit.Origin k a req ∧
    Issued network users sigs ρ book k req.val x.inv.ops approval ∧
    approval.ticket.signature.root = x.inv.entry.name ∧
    (∀ i, ¬ SignerTimeline.Before (MultiSigner.events xs) i (.key k)) ∧
    ∀ r : Route, x.inv.entry.name = r.name →
      ∃ q, Priced (venue approval.ticket) r users ρ approval.ticket q ∧
        instructions (venue approval.ticket) r q = x.inv.ops ∧
        Settlement (venue approval.ticket) r q (MultiSigner.ledger s a) final

theorem position {pre post : List LedgerEvent} {e : LedgerEvent}
    (reviewed : book.all (review network users sigs ρ venue) = true)
    (h : NativeIntent.Linked entries table sigs network users ρ book s xs chain enc protect m pre e post) :
    Position table sigs network users ρ venue book s xs m pre e post := by
  obtain ⟨a,x,b,first,o,last,final,k,req,approval,_,_,_,_,_,split,seq,ran,_,site,_,here,
    before,after,tag,origin,issued,_,name,_,_,_,_,_,_,_,_,_,_,_,_,hidden,_⟩ := h
  exact ⟨a,x,b,first,o,last,final,k,req,approval,split,seq,ran,site,here,before,after,tag,origin,
    issued,name,hidden,fun _ eq => SwapIntent.committed reviewed issued (name.trans eq) ran⟩


def Checked (entries : List Entry) (table : List Rule) (sigs : List Signature) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (venue : Ticket → Venue n) (book : List (Approval n)) (s : Ledger.State n)
    (xs : List (Step p n)) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store) (out : Record),
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    audit table (AssetPath.internal table s (invocations xs)) (verifier p)
      network users sigs ρ venue book chain enc protect m
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧
      NativeIntent.Linked entries table sigs network users ρ
        (select (NativeInput.capture s (inputs xs)) book) s xs chain enc protect m pre e post ∧
      Position table sigs network users ρ venue
        (select (NativeInput.capture s (inputs xs)) book) s xs m pre e post

theorem verified (approved : AssetAccess.approved entries)
    (cert : Certified entries table) (abi : Complete entries sigs) : Checked entries table sigs := by
  intro n p network users ρ venue book s xs chain enc protect m w cs rs z out codec start safe budget exec made
  dsimp only [audit] at made
  split at made
  · rename_i reviewed
    rw [NativeFocus.verified table] at made
    obtain ⟨check,same,storage,_,each⟩ := NativeIntent.verified approved cert abi network users ρ _
      s xs chain enc protect m w cs rs z out codec start safe budget exec made
    refine ⟨check,same,storage,?_⟩
    intro pre e post cut hit
    obtain ⟨loc,linked⟩ := each pre e post cut hit
    exact ⟨loc,linked,position reviewed linked⟩
  · contradiction

end SoraSwap.NativeSwapIntent
