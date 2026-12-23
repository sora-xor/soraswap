/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentGuard

/-! Lift fragment checks for the actual signer to mapped asset operations.
Untagged rows remain in all balance equations. -/
namespace SoraSwap.FragmentJournal
open AssetAccess AssetTrace SignedHistory
open Privacy (Bytes)
open CanonicalRequest (Accepted)
open Ledger (State debit credit)
open SignedCalls (Context Sent)
open SignerJournal (Inputs Request)
open CurlRelease.Projection (codecs)

variable {c : Context} {a : Inputs c} {ch : Channel c} {s : Sent c}
  {n : Nat} {state : State n} {xs : List (Call n)} {entries : List Entry}
  {e : Entry} {r : Accepted} {field part : Bytes}

def fields (a : Inputs c) (s : Sent c) :=
  a.initial s :: c.json s.call.original :: s.wire.body :: SignerWire.fields (a.destination s)

def audit (a : Inputs c) (ch : Channel c) :=
  ch.events.all fun event => match event with
    | .call send => (fields a send).all
        (FragmentGuard.check (codecs a.codecs) (SignerWire.credentials send.call.secret))
    | .other _ => true

theorem audited : audit a ch = true ↔
    ∀ send, SignedCalls.Event.call send ∈ ch.events → ∀ b ∈ fields a send,
      FragmentGuard.check (codecs a.codecs) (SignerWire.credentials send.call.secret) b = true := by
  rw [audit,List.all_eq_true]
  constructor
  · exact fun h send m => List.all_eq_true.mp (h _ m)
  · intro h event m
    cases event with
    | call send => exact List.all_eq_true.mpr (h send m)
    | other => rfl

theorem original (ok : audit a ch = true) : SignerJournal.audit a ch = true := by
  apply SignerJournal.audited.mpr
  intro send mem
  have one : ∀ b ∈ fields a send, SignerWire.check a.codecs (some send.call.secret) b = true :=
    fun b m => Bool.or_eq_true_iff.mpr (.inr (FragmentGuard.original (audited.mp ok send mem b m)))
  rw [SignerJournal.check]
  simp only [Bool.and_eq_true,SignerWire.routed]
  refine ⟨⟨one _ (by simp [fields]),one _ (by simp [fields])⟩,?_⟩
  intro b m
  apply one
  simp [fields] at m ⊢
  grind

theorem safe (ok : audit a ch = true) (member : SignedCalls.Event.call s ∈ ch.events)
    (present : field ∈ fields a s) (inside : List.IsInfix part field) :
    SignerWire.Safe a.codecs s.call.secret c.sk part := by
  exact FragmentGuard.signer (SignerWire.direct s.secret) (audited.mp ok s member field present) inside

def Protected (a : Inputs c) (ch : Channel c) (e : Entry) (r : Accepted) :=
  Request a ch e r ∧ ∃ send : Sent c, SignedCalls.Event.call send ∈ ch.events ∧
    SignerJournal.Private a send r ∧
    ∀ b ∈ fields a send, ∀ fragment, List.IsInfix fragment b →
      SignerWire.Safe a.codecs send.call.secret c.sk fragment

def Cause (a : Inputs c) (ch : Channel c) (e : Entry) (r : Accepted) :=
  ch.world.exposedKey ch.key ∨ Collision ch r ∨ Protected a ch e r

theorem upgrade (ok : audit a ch = true) (why : SignerJournal.Cause a ch e r) :
    Cause a ch e r := by
  rcases why with leak|clash|req
  · exact .inl leak
  · exact .inr (.inl clash)
  · refine .inr (.inr ⟨req,?_⟩)
    obtain ⟨send,mem,proof,_⟩ := req
    exact ⟨send,mem,proof,fun _ m _ h => safe ok mem m h⟩

def Checked (entries : List Entry) : Prop :=
  ∀ {n c} (a : Inputs c) (ch : Channel c) (state : State n) (xs : List (Call n)),
    Mapped entries (xs.map Call.inv) → Tagged ch xs → audit a ch = true →
    Balanced state (execute state (xs.map Call.inv)) (log state xs) ∧
    (∀ before row after, log state xs = before ++ row :: after →
      Occurrence state xs before row after ∧ Attributed entries row.entry row.op ∧
      ∀ r, row.tag = some r → Cause a ch row.entry r) ∧
    ∀ asset i, (execute state (xs.map Call.inv)).balance asset i +
        amount false true asset i (log state xs) < state.balance asset i →
      ∃ row ∈ log state xs, ∃ r, row.tag = some r ∧ row.op.asset = asset ∧
        credit i row.op.action < debit i row.op.action ∧ Attributed entries row.entry row.op ∧
        Cause a ch row.entry r

theorem verified (pass : approved entries = true) : Checked entries := by
  intro n c a ch state xs mapped tagged ok
  obtain ⟨balances,rows,losses⟩ :=
    SignerJournal.verified (SignedHistory.checked pass) a ch state xs mapped tagged (original ok)
  refine ⟨balances,?_,?_⟩
  · intro before row after eq
    obtain ⟨occ,attr,req⟩ := rows before row after eq
    exact ⟨occ,attr,fun r tag => upgrade ok (req r tag)⟩
  · intro asset i less
    obtain ⟨row,mem,req,tag,hit,loss,attr,why⟩ := losses asset i less
    exact ⟨row,mem,req,tag,hit,loss,attr,upgrade ok why⟩

theorem committed {before after : List (Row n)} {row : Row n} {view : Bytes}
    (pass : approved entries = true) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) (ok : audit a ch = true)
    (position : log state xs = before ++ row :: after) (tag : row.tag = some r)
    (intact : ¬ ch.world.exposedKey ch.key) (distinct : ¬ Collision ch r)
    (inside : List.IsInfix part r.val.body) (reading : CurlRelease.Reading part view) :
    Occurrence state xs before row after ∧ Attributed entries row.entry row.op ∧
    Request a ch row.entry r ∧ CurlRelease.Hidden c.sk view ∧
    PrivateRecordPrivacy.Excludes c.sk view ∧
    (∀ w, SignerSpelling.Spelling c.sk w → ¬ List.IsInfix w view) ∧ SeedScreen.Hidden c.sk view := by
  obtain ⟨occ,attr,why⟩ := (verified pass a ch state xs mapped tagged ok).2.1 before row after position
  obtain ⟨req,s,_,bound,protectedFields⟩ :=
    ((why r tag).resolve_left intact).resolve_left distinct
  have sub : List.IsInfix part s.wire.body := by rw [bound.1] at inside; exact inside
  have fieldOK := protectedFields _ (by simp [fields]) part sub
  exact ⟨occ,attr,req,(fieldOK.2 part view (List.prefix_refl _) reading).2⟩

end SoraSwap.FragmentJournal
