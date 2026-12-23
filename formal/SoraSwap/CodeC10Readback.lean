/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Scan

/-!
An interrupted copy of an output stream cannot authorize release.
Use the read status of every fragment, including a failed read that
delivered apparently clean bytes. Only the success case requires a
correspondence between reads and the intended channel.
-/
namespace SoraSwap.CodeC10Readback
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open CodeC10Scan (Cursor start advance finish run partition)
open CodeC10Privacy (Channel Packet chunks stream)
open SignerTimeline (Event Population)

variable {c : Codecs} {k : Credentials} {p : Population}
  {es : List (Event p)} {idle : List Nat} {texts : List String}
  {files : List (Bool × Bytes)} {ps : List Packet} {ch : Channel}

def read (c : Codecs) (k : Credentials) (s : Cursor) : List (Bool × Bytes) → Bool
  | [] => finish c k s
  | (false, _) :: _ => false
  | (true, x) :: xs => match advance c k s x with
    | none => false
    | some t => read c k t xs

theorem accepted (s : Cursor) (files : List (Bool × Bytes)) :
    read c k s files = true ↔
    (∀ f ∈ files, f.1 = true) ∧ run c k s (files.map Prod.snd) = true := by
  induction files generalizing s with
  | nil => simp [read, run]
  | cons file rest ih =>
    rcases file with ⟨_ | _, x⟩
    · simp [read]
    · simp only [read, List.map_cons, run]
      cases advance c k s x with
      | none => simp
      | some t => simp [ih]

theorem interrupted {bad : Bool × Bytes} (hit : bad ∈ files) (fail : bad.1 = false)
    (s : Cursor) : read c k s files = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact Bool.false_ne_true (fail.symm.trans (((accepted s files).mp ok).1 bad hit))

/-- The same public bytes alone do not excuse an interrupted read. -/
theorem authorized
    (same : (∀ f ∈ files, f.1 = true) → (files.map Prod.snd).flatten = stream ch ps) :
    (PrivateCoverage.ready c k es idle texts && read c k start files) = true ↔
    (∀ f ∈ files, f.1 = true) ∧ PrivateCoverage.scan c k es idle texts (chunks ch ps) = true := by
  rw [Bool.and_eq_true, accepted, PrivateCoverage.scan, Bool.and_eq_true]
  constructor
  · rintro ⟨ready, good, pass⟩
    exact ⟨good, ready, (partition ch ps _ (same good)).mp pass⟩
  · rintro ⟨good, ready, pass⟩
    exact ⟨ready, good, (partition ch ps _ (same good)).mpr pass⟩

theorem protects
    (same : (∀ f ∈ files, f.1 = true) → (files.map Prod.snd).flatten = stream ch ps)
    (ok : (PrivateCoverage.ready c k es idle texts && read c k start files) = true) :
    ∀ i, CredentialBinding.Uses es i ∨ i ∈ idle →
      PrivateCoverage.Protected (p.secret i) (files.map Prod.snd).flatten ∧
      PrivateRecordPrivacy.TextSafe (p.secret i) (files.map Prod.snd).flatten := by
  obtain ⟨good, scan⟩ := (authorized same).mp ok
  rw [same good]
  exact fun _ use => ⟨PrivateCoverage.signer scan use, PrivateCoverage.signer_text scan use⟩

abbrev Reads := Channel → List (Bool × Bytes)

def succeeded (r : Reads) := ∀ ch, ∀ f ∈ r ch, f.1 = true

def parts (r : Reads) (ch : Channel) := (r ch).map Prod.snd

def channels (c : Codecs) (k : Credentials) (r : Reads) : Bool :=
  [Channel.publication, .frame, .combined].all fun ch => read c k start (r ch)

def approve (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (r : Reads) : Bool :=
  PrivateCoverage.ready c k es idle texts && channels c k r

theorem approval (r : Reads) :
    approve c k es idle texts r = true ↔ succeeded r ∧
      PrivateCoverage.Complete c k es idle texts ∧ ∀ ch, run c k start (parts r ch) = true := by
  rw [approve, Bool.and_eq_true, PrivateCoverage.ready_iff, channels, List.all_eq_true]
  constructor
  · rintro ⟨complete, pass⟩
    have each (ch : Channel) := (accepted start (r ch)).mp (pass ch (by cases ch <;> simp))
    exact ⟨fun ch => (each ch).1, complete, fun ch => (each ch).2⟩
  · exact fun ⟨good, complete, pass⟩ =>
      ⟨complete, fun ch _ => (accepted start _).mpr ⟨good ch, pass ch⟩⟩

open CodeC10Events (Admitted observed service)
open CodePublicFrame (Names extra)
open CodeC10Policy (Loaded)
open MultiSigner (Step Row journal events)

/-- All three captures must finish. We require byte correspondence only in
    that case, so a failed capture need not agree even on its last fragment. -/
def Disclosure (images : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α : Type} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    {calls : List (CodeC10Events.Event α String)} {names : Names n}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String} {r : Reads},
    m.entries = bundle → m.functions = AssetBindings.all → SourceAudit.Reviewed d m ticks s xs →
    Admitted images calls → CodeC10Capture.Capture d m ticks s xs calls →
    CodePublicLog.Normal names d.resolve ((journal s xs).map Row.op) (calls.map service) →
    (succeeded r → ∀ ch, (parts r ch).flatten = stream ch (calls.map observed)) →
    let ok := approve c k (events xs) idle texts r = true
    (ok ↔ succeeded r ∧
      CodeC10Privacy.Checked c k idle texts names s xs ((calls.map service).map extra) = true) ∧
    (ok → ∀ ch,
      let bytes := (parts r ch).flatten
      CodeLogProtection.Safe p xs s bytes c texts ∧
      ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle →
        PrivateCoverage.Protected (p.secret i) bytes ∧ PrivateRecordPrivacy.TextSafe (p.secret i) bytes)

theorem disclosure {images : List Loaded} {bundle : List AssetAccess.Entry}
    (checked : CodeC10Scan.Partitions images bundle) : Disclosure images bundle := by
  intro n α p s xs d m ticks calls names c k idle texts r entries functions audit valid
    capture normal same ok
  have full (good : succeeded r) := checked (c := c) (k := k) (idle := idle) (texts := texts)
    (parts := parts r) entries functions audit valid capture normal (same good)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro pass
    obtain ⟨good, clean⟩ := (approval r).mp pass
    exact ⟨good, (full good).1.mpr clean⟩
  · rintro ⟨good, clean⟩
    exact (approval r).mpr ⟨good, (full good).1.mp clean⟩
  · intro pass
    obtain ⟨good, clean⟩ := (approval r).mp pass
    exact (full good).2 clean

end SoraSwap.CodeC10Readback
