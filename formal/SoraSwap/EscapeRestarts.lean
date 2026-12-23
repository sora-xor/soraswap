/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerJournal

/-! A fresh consumer may start inside a multi-byte escape. Check the
initial suffix and the suffix following each backslash. Every other
start is already covered by dropping a literal byte. -/
namespace SoraSwap.EscapeRestarts

open Privacy (Bytes)
open OutputEscapes (decode)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected)
open SeedApproval (guard)

def after (test : Bytes → Bool) : Bytes → Bool
  | [] => true
  | b :: rest => (b != 92 || test rest) && after test rest

def allStarts (test : Bytes → Bool) (raw : Bytes) :=
  test raw && after test raw

variable {test : Bytes → Bool} {raw part : Bytes} {b : UInt8}
  {c : Codecs} {k : Credentials}

theorem exhaustive (step : ∀ x xs, x ≠ 92 → test (x :: xs) = true → test xs = true) :
    allStarts test raw = true ↔ ∀ rest, List.IsSuffix rest raw → test rest = true := by
  induction raw with
  | nil => simp [allStarts,after]
  | cons x xs ih =>
    rw [allStarts,Bool.and_eq_true,after,Bool.and_eq_true]
    constructor
    · rintro ⟨head,next,done⟩ rest sub
      have tail : test xs = true := by
        by_cases slash : x = 92
        · simpa [slash] using next
        · exact step x xs slash head
      have suffixes := ih.mp (Bool.and_eq_true_iff.mpr ⟨tail,done⟩)
      obtain ⟨left,eq⟩ := sub
      cases left with
      | nil => exact (List.nil_append rest ▸ eq : rest = x :: xs) ▸ head
      | cons a l => exact suffixes rest ⟨l,(List.cons.inj eq).2⟩
    · intro every
      have tail := (Bool.and_eq_true_iff.mp (ih.mpr fun r h =>
        every r (h.trans (List.suffix_cons ..))))
      exact ⟨every _ (List.suffix_refl _),Bool.or_eq_true_iff.mpr (.inr tail.1),tail.2⟩

theorem skip (none : (92 : UInt8) ∉ raw) : after test raw = true := by
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at none
    simp [after,Ne.symm none.1,ih none.2]

theorem one (none : (92 : UInt8) ∉ raw) : allStarts test raw = test raw := by
  simp [allStarts,skip none]

theorem intervals {P : Bytes → Prop}
    (step : ∀ x xs, x ≠ 92 → test (x :: xs) = true → test xs = true)
    (spec : ∀ xs, test xs = true ↔ ∀ y, List.IsPrefix y xs → P y) :
    allStarts test raw = true ↔ ∀ y, List.IsInfix y raw → P y := by
  rw [exhaustive step]
  constructor
  · rintro checks y ⟨left,right,rfl⟩
    exact (spec (y ++ right)).mp (checks _ ⟨left,(List.append_assoc ..).symm⟩) _ ⟨right,rfl⟩
  · intro all rest sub
    exact (spec _).mpr fun _ pre => all _ (pre.isInfix.trans sub.isInfix)

theorem dropLiteral (literal : b ≠ 92) : List.IsSuffix (decode raw) (decode (b :: raw)) := by
  exact ⟨[b],by simp [decode,OutputEscapes.run,OutputEscapes.next,literal]⟩

theorem seedTail (literal : b ≠ 92) {tokens : List String}
    (ok : SeedScreen.clear tokens (b :: raw) = true) : SeedScreen.clear tokens raw = true := by
  apply SeedScreen.checked.mpr
  intro t mem key parse
  obtain ⟨first,second⟩ := SeedScreen.checked.mp ok t mem key parse
  exact ⟨SeedScreen.sub first (List.suffix_cons ..).isInfix,
    SeedScreen.sub second (dropLiteral literal).isInfix⟩

theorem tail (literal : b ≠ 92) (ok : guard c k (b :: raw) = true) :
    guard c k raw = true := by
  apply SeedApproval.prefixes.mpr
  rintro xs ⟨right,rfl⟩
  obtain ⟨first,extra⟩ := SeedApproval.checked.mp
    (SeedApproval.prefixes.mp ok (b :: xs) ⟨right,rfl⟩)
  obtain ⟨limit,words,seeds⟩ := CurlPrefixes.single.mp first
  have sub : List.IsInfix xs (b :: xs) := (List.suffix_cons ..).isInfix
  have plain : List.IsInfix (decode xs) (decode (b :: xs)) := (dropLiteral literal).isInfix
  apply SeedApproval.checked.mpr
  refine ⟨CurlPrefixes.single.mpr ⟨Nat.le_trans sub.length_le limit,?_,?_⟩,?_⟩
  · intro t covered
    obtain ⟨a,d⟩ := words t covered
    exact ⟨fun h => a (h.trans sub),fun h => d (h.trans plain)⟩
  · intro t selected key parse
    obtain ⟨a,d⟩ := seeds t selected key parse
    exact ⟨a.substream sub,d.substream plain⟩
  · simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at extra ⊢
    exact seedTail literal extra

theorem fragments :
    allStarts (guard c k) raw = true ↔
      ∀ bs, List.IsInfix bs raw → SeedScreen.passed c k [(true,bs)] = true := by
  exact intervals (fun _ _ => tail) (fun _ => SeedApproval.prefixes)

theorem sameSeeds :
    allStarts (SeedScreen.clear (selected c k)) raw = SeedIntervals.check c k raw := by
  apply Bool.eq_iff_iff.mpr
  rw [SeedIntervals.intervals]
  exact intervals (fun _ _ h => seedTail h) SeedIntervals.prefixes

theorem narrow (ok : allStarts (guard c k) raw = true) (inside : List.IsInfix part raw) :
    guard c k part = true := by
  exact SeedApproval.prefixes.mpr fun _ pre => fragments.mp ok _ (pre.isInfix.trans inside)

open CurlRelease.Projection (codecs)
open SignerWire (credentials)
open SignedCalls (Context Sent)
open SignerJournal (Inputs)
open SignedHistory (Channel)
open CanonicalRequest (Accepted)

variable {ctx : Context} {ch : Channel ctx} {a : Inputs ctx} {r : Accepted}

def screen (a : Inputs ctx) (ch : Channel ctx) :=
  SignerJournal.audit a ch &&
    ch.events.all fun event => match event with
      | .call s => after (guard (codecs a.codecs) (credentials s.call.secret)) s.wire.body
      | .other _ => true

theorem checked (ok : screen a ch = true) {s : Sent ctx}
    (mem : SignedCalls.Event.call s ∈ ch.events) (inside : List.IsInfix part s.wire.body) :
    SignerWire.Safe a.codecs s.call.secret ctx.sk part := by
  obtain ⟨audit,more⟩ := Bool.and_eq_true_iff.mp ok
  have bound := SignerWire.direct s.secret
  obtain ⟨_,route⟩ := Bool.and_eq_true_iff.mp (SignerJournal.audited.mp audit s mem)
  have body : SignerWire.check a.codecs (some s.call.secret) s.wire.body = true :=
    SignerWire.routed.mp route _ (by simp)
  have full := SeedApproval.prefixes.mpr ((SignerWire.passes bound).mp body)
  have all : allStarts (guard (codecs a.codecs) (credentials s.call.secret)) s.wire.body = true :=
    Bool.and_eq_true_iff.mpr ⟨full,List.all_eq_true.mp more _ mem⟩
  apply SignerWire.protects bound
  exact (SignerWire.passes bound).mpr (SeedApproval.prefixes.mp (narrow all inside))

theorem committed {n : Nat} {state : Ledger.State n} {xs : List (SignedHistory.Call n)}
    {before rest : List (SignedHistory.Row n)} {row : SignedHistory.Row n}
    {entries : List AssetAccess.Entry} {view : Bytes}
    (base : SignerJournal.Checked entries)
    (mapped : AssetTrace.Mapped entries (xs.map SignedHistory.Call.inv))
    (tagged : SignedHistory.Tagged ch xs) (ok : screen a ch = true)
    (atRow : SignedHistory.log state xs = before ++ row :: rest) (tag : row.tag = some r)
    (intact : ¬ ch.world.exposedKey ch.key) (distinct : ¬ SignedHistory.Collision ch r)
    (inside : List.IsInfix part r.val.body) (read : CurlRelease.Reading part view) :
    CurlRelease.Hidden ctx.sk view ∧ SeedScreen.Hidden ctx.sk view := by
  obtain ⟨_,_,why⟩ :=
    (base a ch state xs mapped tagged (Bool.and_eq_true_iff.mp ok).1).2.1 before row rest atRow
  obtain ⟨s,mem,proof,_⟩ := ((why r tag).resolve_left intact).resolve_left distinct
  rw [proof.1] at inside
  have safe := checked ok mem inside
  obtain ⟨_,no,_,_,packed⟩ := safe.2 part view (List.prefix_refl _) read
  exact ⟨no,packed⟩

/-- A live prefix check on a field without backslashes already suffices
for every independent restart. This does not require a history audit. -/
theorem ordinary {s : String} {key : SigningBoundary.Seed} {view : Bytes}
    (bound : SignerWire.Bound s key) (ok : SignerWire.check c (some s) raw = true)
    (literal : (92 : UInt8) ∉ raw) (inside : List.IsInfix part raw)
    (read : CurlRelease.Reading part view) :
    CurlRelease.Hidden key view ∧ SeedScreen.Hidden key view := by
  have full := SeedApproval.prefixes.mpr ((SignerWire.passes bound).mp ok)
  have all : allStarts (guard (codecs c) (credentials s)) raw = true := (one literal).trans full
  have pass := (SignerWire.passes bound).mpr (SeedApproval.prefixes.mp (narrow all inside))
  obtain ⟨_,no,_,_,packed⟩ :=
    (SignerWire.protects bound pass).2 part view (List.prefix_refl _) read
  exact ⟨no,packed⟩

theorem sameAudit (plain : ∀ s, SignedCalls.Event.call s ∈ ch.events →
    (92 : UInt8) ∉ s.wire.body) : screen a ch = SignerJournal.audit a ch := by
  unfold screen
  cases SignerJournal.audit a ch
  · rfl
  rw [Bool.true_and]
  apply List.all_eq_true.mpr
  intro e mem
  cases e with
  | call s => exact skip (plain _ mem)
  | other => rfl

end SoraSwap.EscapeRestarts
