/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerWire
import SoraSwap.SignedHistory

/-! Bind the key protected by the proxy to the signing witness for every
tagged principal operation. The host supplies the journal tags, the
credential history and the actual endpoint and initial request for each
send. No injectivity assumption on the body digest is needed. -/
namespace SoraSwap.SignerJournal

open AssetAccess AssetTrace SignedHistory
open CanonicalRequest (Accepted)
open Privacy (Bytes)
open Ledger (State credit debit)
open SignedCalls (Context Sent)
open SignerWire (Destination Safe)

structure Inputs (c : Context) where
  codecs : ResponseTokens.Codecs
  destination : Sent c → Destination
  initial : Sent c → Bytes

variable {c : Context} {n : Nat} {a : Inputs c} {ch : Channel c}
  {entries : List Entry} {state : State n} {xs : List (Call n)}
  {r : Accepted} {e : Entry} {run : Sent c}

def check (a : Inputs c) (run : Sent c) :=
  let secret := some run.call.secret
  SignerWire.check a.codecs secret (a.initial run) &&
    SignerWire.check a.codecs secret (c.json run.call.original) &&
    SignerWire.route a.codecs secret (a.destination run)
      (some run.wire.body) (some run.wire.body)

def audit (a : Inputs c) (ch : Channel c) :=
  ch.events.all fun event =>
    match event with
    | .call sent => check a sent
    | .other _ => true

theorem audited : audit a ch = true ↔
    ∀ s, SignedCalls.Event.call s ∈ ch.events → check a s = true := by
  rw [audit,List.all_eq_true]
  exact ⟨fun h s mem => h _ mem,fun h event mem => by cases event with
    | call s => exact h s mem
    | other => rfl⟩

theorem sameSend :
    check a run = true ↔
      SignerWire.detached a.codecs (a.destination run) (a.initial run)
        c.blake c.sha c.json run.tx run.http run.call = some run.wire := by
  rw [SignerWire.detached_iff]
  simp [check,run.ok,and_assoc]

def Private (a : Inputs c) (s : Sent c) (r : Accepted) : Prop :=
  r.val = s.req ∧ r.val.body = c.json s.wire.fields ∧
  Safe a.codecs s.call.secret c.sk (a.initial s) ∧
  Safe a.codecs s.call.secret c.sk (c.json s.call.original) ∧
  Safe a.codecs s.call.secret c.sk r.val.body ∧
  ∀ b ∈ SignerWire.fields (a.destination s), Safe a.codecs s.call.secret c.sk b

theorem protectedSend (passes : audit a ch = true)
    (mem : SignedCalls.Event.call run ∈ ch.events) (eq : r.val = run.req) :
    Private a run r := by
  have pass := sameSend.mp (audited.mp passes run mem)
  obtain ⟨sk,pk,payload,inner,outer,keyHex,sig,link,privateFields⟩ := SignerWire.linked pass
  have same : sk = c.sk := Option.some.inj (link.secret.symm.trans run.secret)
  subst sk
  refine ⟨eq,?_,?_⟩
  · rw [eq]
    exact link.serialized
  · rw [eq]
    exact privateFields

def Request (a : Inputs c) (ch : Channel c) (e : Entry) (r : Accepted) : Prop :=
  ∃ s : Sent c, SignedCalls.Event.call s ∈ ch.events ∧ Private a s r ∧
    s.exchange.selected = ch.account ∧
    s.call.original "authority" = some ch.account ∧
    s.call.original "payload" = c.fields r.val.body "payload" ∧
    ∃ sig address moduleName method, s.Evidence sig ∧
      s.call.original "contract_address" = some address ∧
      s.call.original "entrypoint" = some method ∧
      ch.resolve address = some moduleName ∧ e.name = moduleName ++ "." ++ method

def Cause (a : Inputs c) (ch : Channel c) (e : Entry) (r : Accepted) : Prop :=
  ch.world.exposedKey ch.key ∨ Collision ch r ∨ Request a ch e r

theorem cause (passes : audit a ch = true)
    (why : ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch e r) :
    Cause a ch e r := by
  rcases why with leak | clash | ⟨s,mem,eq,rest⟩
  · exact .inl leak
  · exact .inr (.inl clash)
  · exact .inr (.inr ⟨s,mem,protectedSend passes mem eq,rest⟩)

def Checked (entries : List Entry) : Prop :=
  ∀ {n c} (a : Inputs c) (ch : Channel c) (s : State n) (xs : List (Call n)),
    Mapped entries (xs.map Call.inv) → Tagged ch xs → audit a ch = true →
    Balanced s (execute s (xs.map Call.inv)) (log s xs) ∧
    (∀ before row after, log s xs = before ++ row :: after →
      Occurrence s xs before row after ∧ Attributed entries row.entry row.op ∧
      ∀ r, row.tag = some r → Cause a ch row.entry r) ∧
    ∀ asset i, (execute s (xs.map Call.inv)).balance asset i + amount false true asset i (log s xs) <
      s.balance asset i →
      ∃ row ∈ log s xs, ∃ r, row.tag = some r ∧ row.op.asset = asset ∧
        credit i row.op.action < debit i row.op.action ∧ Attributed entries row.entry row.op ∧
        Cause a ch row.entry r

theorem verified (base : SignedHistory.Checked entries) : Checked entries := by
  intro n c a ch s xs mapped tagged passes
  obtain ⟨balanced,loss,whereAt,recorded⟩ := base ch s xs mapped tagged
  refine ⟨balanced,?_,?_⟩
  · intro before row after eq
    obtain ⟨root,_,why⟩ := recorded row (by simp [eq])
    exact ⟨whereAt before row after eq,root,fun r tag => cause passes (why r tag)⟩
  · intro asset i drop
    obtain ⟨row,mem,r,tag,hit,debit,root,why⟩ := loss asset i drop
    exact ⟨row,mem,r,tag,hit,debit,root,cause passes why⟩

/-- Every named operation uses the same signing seed, independent of
which protected representation or prefix the observer can read. -/
theorem readable {before after : List (Row n)} {row : Row n} {part view : Bytes}
    (bundle : Checked entries) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) (passes : audit a ch = true)
    (whereAt : log state xs = before ++ row :: after) (tag : row.tag = some r)
    (intact : ¬ ch.world.exposedKey ch.key) (distinct : ¬ Collision ch r)
    (cut : List.IsPrefix part r.val.body) (reading : CurlRelease.Reading part view) :
    Occurrence state xs before row after ∧ Attributed entries row.entry row.op ∧
    Request a ch row.entry r ∧ CurlRelease.Hidden c.sk view ∧ SeedScreen.Hidden c.sk view := by
  obtain ⟨position,root,why⟩ :=
    (bundle a ch state xs mapped tagged passes).2.1 before row after whereAt
  have witness : Request a ch row.entry r :=
    ((why r tag).resolve_left intact).resolve_left distinct
  refine ⟨position,root,witness,?_⟩
  obtain ⟨sent,_,protectedRun,_⟩ := witness
  have guard := protectedRun.2.2.2.2.1
  obtain ⟨_,no,_,_,packed⟩ := guard.2 part view cut reading
  exact ⟨no,packed⟩

theorem rejected {before after : List (Row n)} {row : Row n}
    {part view wire message : Bytes}
    (bundle : Checked entries) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) (whereAt : log state xs = before ++ row :: after)
    (tag : row.tag = some r) (intact : ¬ ch.world.exposedKey ch.key)
    (distinct : ¬ Collision ch r) (cut : List.IsPrefix part r.val.body)
    (reading : CurlRelease.Reading part view) (sub : List.IsInfix wire view)
    (encoding : SeedCompact.Spells wire message) (leak : List.IsInfix c.sk.val message) :
    audit a ch = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have result := readable bundle mapped tagged yes whereAt tag intact distinct cut reading
  exact result.2.2.2.2 sub encoding leak

end SoraSwap.SignerJournal
