/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Needles
import SoraSwap.CodeC10Window

/-!
Equivalence of a bounded-state scan and the complete C10 disclosure
test under any partition of the same byte stream. Only a final pass
authorizes release. An incomplete escape can still change meaning.
-/
namespace SoraSwap.CodeC10Scan
open CodeC10Boundary (Clean Safe split restart passed_iff)
open CodeC10Needles (clear clear_iff fits width)
open CodeC10Window (keep window bound)
open ClientEcho (Credentials)
open ClientEcho.Projection (maximum passed)
open CodeC10Privacy (Channel Packet chunks stream)
open OutputEscapes (decode)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

structure Cursor where
  count : Nat
  raw : Bytes
  plain : Bytes
  pending : Bytes

def start : Cursor := ⟨0, [], [], []⟩

variable {c : Codecs} {k : Credentials} {s t : Cursor} {x y : Bytes}

def Bounded (c : Codecs) (k : Credentials) (s : Cursor) :=
  s.count ≤ maximum ∧ s.raw.length ≤ width c k ∧ s.plain.length ≤ width c k ∧
    s.pending.length ≤ 11

def advance (c : Codecs) (k : Credentials) (s : Cursor) (x : Bytes) : Option Cursor :=
  if s.count + x.length ≤ maximum then
    let d := split (s.pending ++ x)
    let a := s.raw ++ x
    let b := s.plain ++ d.1
    if clear c k a && clear c k b then
      some ⟨s.count + x.length, keep (width c k) a, keep (width c k) b, d.2⟩
    else none
  else none

theorem limited (ok : advance c k s x = some t) : Bounded c k t := by
  unfold advance at ok
  split at ok <;> try contradiction
  rename_i size
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨size, bound .., bound .., (restart _).1⟩

/-- The remaining tests if the next bytes through end of input are y. -/
def Accepts (c : Codecs) (k : Credentials) (s : Cursor) (y : Bytes) :=
  s.count + y.length ≤ maximum ∧ Clean c k (s.raw ++ y) ∧
    Clean c k (s.plain ++ decode (s.pending ++ y))

theorem resume (s : Cursor) (x y : Bytes) :
    Accepts c k s (x ++ y) ↔ ∃ t, advance c k s x = some t ∧ Accepts c k t y := by
  unfold Accepts
  rw [List.length_append, ← Nat.add_assoc, ← List.append_assoc, ← List.append_assoc,
    (restart (s.pending ++ x)).2.2 y, ← List.append_assoc,
    window (w := width c k) (fun _ _ h => fits h) (s.raw ++ x) y,
    window (w := width c k) (fun _ _ h => fits h) (s.plain ++ _) _]
  unfold advance
  split
  · dsimp only
    split
    · rename_i good
      rw [Bool.and_eq_true, clear_iff, clear_iff] at good
      constructor
      · rintro ⟨size, ⟨_, raw⟩, _, plain⟩
        exact ⟨_, rfl, size, raw, plain⟩
      · rintro ⟨_, h, ok⟩
        cases h
        exact ⟨ok.1, ⟨good.1, ok.2.1⟩, good.2, ok.2.2⟩
    · rename_i bad
      rw [Bool.and_eq_true, clear_iff, clear_iff] at bad
      constructor
      · intro ok
        exact (bad ⟨ok.2.1.1, ok.2.2.1⟩).elim
      · rintro ⟨_, h, _⟩
        contradiction
  · constructor
    · intro h
      have size := h.1
      omega
    · rintro ⟨_, h, _⟩
      contradiction

def finish (c : Codecs) (k : Credentials) (s : Cursor) : Bool :=
  decide (s.count ≤ maximum) && clear c k s.raw &&
    clear c k (s.plain ++ decode s.pending)

def run (c : Codecs) (k : Credentials) (s : Cursor) : List Bytes → Bool
  | [] => finish c k s
  | x :: xs => match advance c k s x with
    | none => false
    | some t => run c k t xs

theorem run_iff (s : Cursor) (xs : List Bytes) :
    run c k s xs = true ↔ Accepts c k s xs.flatten := by
  induction xs generalizing s with
  | nil => simp [run, finish, Accepts, clear_iff, and_assoc]
  | cons x xs ih =>
    rw [run, List.flatten_cons, resume]
    cases h : advance c k s x with
    | none => simp
    | some t => simp [ih]

theorem complete (xs : List Bytes) : run c k start xs = true ↔ Safe c k xs.flatten := by
  simp only [run_iff, Accepts, start, Nat.zero_add, List.nil_append, Safe]

theorem partition (ch : Channel) (ps : List Packet) (xs : List Bytes)
    (same : xs.flatten = stream ch ps) :
    run c k start xs = true ↔ passed c k (chunks ch ps) = true := by
  rw [complete, same, passed_iff]


open CodeC10Events (Admitted observed service)
open CodePublicFrame (Names extra)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open MultiSigner (Step Row journal events)
open SignerTimeline (Population)
open CodeC10Privacy (Checked)

/-- Byte partitions can be unrelated to packet or journal boundaries.
    Require the complete signer and text inventory for the whole history. -/
def Partitions (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α : Type} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    {calls : List (CodeC10Events.Event α String)} {names : Names n}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String}
    {parts : Channel → List Bytes},
    m.entries = bundle → m.functions = AssetBindings.all → SourceAudit.Reviewed d m ticks s xs →
    Admitted files calls → CodeC10Capture.Capture d m ticks s xs calls →
    CodePublicLog.Normal names d.resolve ((journal s xs).map Row.op) (calls.map service) →
    (∀ ch, (parts ch).flatten = stream ch (calls.map observed)) →
    let ok := PrivateCoverage.Complete c k (events xs) idle texts ∧
      ∀ ch, run c k start (parts ch) = true
    (Checked c k idle texts names s xs ((calls.map service).map extra) = true ↔ ok) ∧
    (ok → ∀ ch,
      let bytes := (parts ch).flatten
      CodeLogProtection.Safe p xs s bytes c texts ∧
      ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle →
        PrivateCoverage.Protected (p.secret i) bytes ∧ PrivateRecordPrivacy.TextSafe (p.secret i) bytes)

theorem partitions {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
    (ok : CodeC10Coverage.Verified files bundle table) : Partitions files bundle := by
  intro n α p s xs d m ticks calls names c k idle texts parts entries functions audit valid
    capture normal same clean
  subst bundle
  have aligned := CodeC10Capture.alignment ok functions audit valid capture
  have eq := CodeC10Privacy.canonical (names := names) ok valid aligned normal
  have criterion : Checked c k idle texts names s xs ((calls.map service).map extra) = true ↔
      clean := by
    rw [CodeC10Boundary.checks, CodeC10Boundary.packets, eq]
    constructor
    · intro good
      exact ⟨(PrivateCoverage.scan_iff.mp (good .frame)).1, fun ch =>
        (partition ch _ _ (same ch)).mpr (PrivateCoverage.scan_iff.mp (good ch)).2⟩
    · exact fun h ch => PrivateCoverage.scan_iff.mpr
        ⟨h.1, (partition ch _ _ (same ch)).mp (h.2 ch)⟩
  refine ⟨criterion, ?_⟩
  intro h ch
  dsimp only
  rw [same ch]
  exact (CodeC10Privacy.result ok audit valid aligned normal (criterion.mpr h)).2.2 ch

end SoraSwap.CodeC10Scan
