/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Readback
import SoraSwap.CurlPrefixes
import SoraSwap.SignerSpelling

/-!
A bounded cursor checks all possible prefixes of an asset capture,
including ones ending inside an escape. A read failure still prevents
release. The result is independent of read boundaries and equivalent
to the optimized guard used at the curl boundary.
-/
namespace SoraSwap.CodeC10Prefixes
open CodeC10Scan (Cursor start advance finish Bounded Accepts)
open CodeC10Readback (Reads parts succeeded)
open ClientEcho (Credentials)
open ClientEcho.Projection (passed)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open CodeC10Privacy (Channel stream)
open SignerTimeline (Event Population)

variable {c : Codecs} {k : Credentials} {s t : Cursor} {x y : Bytes}

/-- Check the current prefix before advancing. The last prefix is
checked by the next iteration or at end of input. -/
def walk (c : Codecs) (k : Credentials) : Cursor → Bytes → Option Cursor
  | s, [] => some s
  | s, b :: bs =>
    if finish c k s then (advance c k s [b]).bind fun u => walk c k u bs
    else none

def read (c : Codecs) (k : Credentials) (s : Cursor) : List (Bool × Bytes) → Bool
  | [] => finish c k s
  | (false,_) :: _ => false
  | (true,x) :: rest => match walk c k s x with
    | none => false
    | some t => read c k t rest

theorem bounded (first : Bounded c k s) (ok : walk c k s x = some t) : Bounded c k t := by
  induction x generalizing s with
  | nil => simp only [walk,Option.some.injEq] at ok; exact ok ▸ first
  | cons b bs ih =>
    rw [walk] at ok
    split at ok <;> try contradiction
    obtain ⟨u,step,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact ih (CodeC10Scan.limited step) rest

def All (c : Codecs) (k : Credentials) (s : Cursor) (x : Bytes) :=
  ∀ prefixBytes, List.IsPrefix prefixBytes x → Accepts c k s prefixBytes

theorem stop : finish c k s = true ↔ Accepts c k s [] :=
  CodeC10Scan.run_iff s []

theorem first (s : Cursor) (b : UInt8) (xs : Bytes) :
    All c k s (b :: xs) ↔ finish c k s = true ∧
      ∃ u, advance c k s [b] = some u ∧ All c k u xs := by
  rw [stop]
  constructor
  · intro h
    have seen := h [b] ⟨xs,rfl⟩
    obtain ⟨u,step,_⟩ := (CodeC10Scan.resume s [b] []).mp seen
    refine ⟨h [] ⟨_,rfl⟩,u,step,?_⟩
    rintro p ⟨rest,rfl⟩
    obtain ⟨t,next,accept⟩ := (CodeC10Scan.resume s [b] p).mp (h _ ⟨rest,rfl⟩)
    exact Option.some.inj (next.symm.trans step) ▸ accept
  · rintro ⟨empty,u,step,rest⟩ (_ | ⟨z,zs⟩) ⟨tail,eq⟩
    · exact empty
    · obtain ⟨rfl,same⟩ := List.cons.inj eq
      exact (CodeC10Scan.resume s [z] zs).mpr ⟨u,step,rest zs ⟨tail,same⟩⟩

theorem resume (s : Cursor) (x y : Bytes) :
    All c k s (x ++ y) ↔ ∃ t, walk c k s x = some t ∧ All c k t y := by
  induction x generalizing s with
  | nil => simp [walk]
  | cons b bs ih =>
    rw [List.cons_append,first,walk]
    cases done : finish c k s with
    | false => simp
    | true =>
      cases h : advance c k s [b] with
      | none => simp
      | some t => simp [ih]

theorem accepted (s : Cursor) (chunks : List (Bool × Bytes)) :
    read c k s chunks = true ↔
    (∀ f ∈ chunks, f.1 = true) ∧ All c k s (chunks.map Prod.snd).flatten := by
  induction chunks generalizing s with
  | nil => simp [read,All,stop]
  | cons file rest ih =>
    rcases file with ⟨_ | _,x⟩
    · simp [read]
    simp only [List.map_cons,List.flatten_cons,read,resume]
    cases result : walk c k s x with
    | none => simp
    | some t => simp [ih]

theorem all_iff :
    All c k start x ↔ ∀ p, List.IsPrefix p x → passed c k [(true,p)] = true := by
  have single (p : Bytes) : passed c k [(true,p)] = true ↔ Accepts c k start p := by
    rw [CodeC10Boundary.fields_iff _ (by simp)]
    simp [CodeC10Boundary.Safe,Accepts,start]
  simp only [All,single]

theorem guard (chunks : List (Bool × Bytes)) :
    read c k start chunks = true ↔ (∀ f ∈ chunks, f.1 = true) ∧
      CurlPrefixes.guard c k (chunks.map Prod.snd).flatten = true := by
  rw [accepted,all_iff,CurlPrefixes.guard_iff]

variable {p : Population} {es : List (Event p)} {idle : List Nat} {texts : List String} {r : Reads}

def approve (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (r : Reads) :=
  PrivateCoverage.ready c k es idle texts &&
    [Channel.publication,.frame,.combined].all fun ch => read c k start (r ch)

def Prefixes (c : Codecs) (k : Credentials) (r : Reads) :=
  ∀ ch b, List.IsPrefix b (parts r ch).flatten → passed c k [(true,b)] = true

theorem approval : approve c k es idle texts r = true ↔
    CodeC10Readback.approve c k es idle texts r = true ∧ Prefixes c k r := by
  rw [approve,Bool.and_eq_true,List.all_eq_true,PrivateCoverage.ready_iff,CodeC10Readback.approval]
  constructor
  · rintro ⟨complete,all⟩
    have each (ch : Channel) := (accepted start (r ch)).mp (all ch (by cases ch <;> simp))
    refine ⟨⟨fun ch => (each ch).1,complete,fun ch => ?_⟩,fun ch => all_iff.mp (each ch).2⟩
    exact (CodeC10Scan.run_iff _ _).mpr ((each ch).2 _ ⟨[],List.append_nil _⟩)
  · rintro ⟨⟨good,complete,_⟩,safe⟩
    exact ⟨complete,fun ch _ => (accepted _ _).mpr ⟨good ch,all_iff.mpr (safe ch)⟩⟩

open CodeC10Events (Admitted observed service)
open CodePublicFrame (Names extra)
open CodeC10Policy (Loaded)
open MultiSigner (Step Row journal events)

def Safe (p : Population) {n : Nat} (xs : List (Step p n)) (initial : Ledger.State n)
    (raw : Bytes) (c : Codecs) (idle : List Nat) (texts : List String) :=
  CodeLogProtection.Safe p xs initial raw c texts ∧
    ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle →
      PrivateCoverage.Protected (p.secret i) raw ∧
      ∀ view part, CurlRelease.Reading raw view → List.IsInfix part view →
        ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part

/-- The pre-existing disclosure theorem identifies the complete bytes
with the public asset history. Approval also requires the same credential
checks for each possible interruption of any of its three channels. -/
def Disclosure (images : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α : Type} {p : Population} {initial : Ledger.State n} {xs : List (Step p n)}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    {calls : List (CodeC10Events.Event α String)} {names : Names n}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String} {r : Reads},
    m.entries = bundle → m.functions = AssetBindings.all → SourceAudit.Reviewed d m ticks initial xs →
    Admitted images calls → CodeC10Capture.Capture d m ticks initial xs calls →
    CodePublicLog.Normal names d.resolve ((journal initial xs).map Row.op) (calls.map service) →
    (succeeded r → ∀ ch, (parts r ch).flatten = stream ch (calls.map observed)) →
    let ok := approve c k (events xs) idle texts r = true
    (ok ↔ succeeded r ∧ CodeC10Privacy.Checked c k idle texts names initial xs
      ((calls.map service).map extra) = true ∧ Prefixes c k r) ∧
    (ok → ∀ ch b, List.IsPrefix b (stream ch (calls.map observed)) →
      Safe p xs initial b c idle texts)

theorem disclosure {images : List Loaded} {bundle : List AssetAccess.Entry}
    (checked : CodeC10Readback.Disclosure images bundle) : Disclosure images bundle := by
  intro n α p initial xs d m ticks calls names c k idle texts r entries functions audit valid
    capture normal same ok
  have full := checked (c := c) (k := k) (idle := idle) (texts := texts) (r := r)
    entries functions audit valid capture normal same
  constructor
  · unfold ok
    rw [approval,full.1,and_assoc]
  intro pass ch b earlier
  obtain ⟨base,prefixes⟩ := approval.mp pass
  obtain ⟨good,complete,_⟩ := (CodeC10Readback.approval r).mp base
  rw [← same good ch] at earlier
  have scan : PrivateCoverage.scan c k (events xs) idle texts [(true,b)] = true :=
    PrivateCoverage.scan_iff.mpr ⟨complete,prefixes ch b earlier⟩
  refine ⟨by simpa using CodeLogProtection.protectedStream audit scan,?_⟩
  intro i use
  have text : PrivateRecordPrivacy.TextSafe (p.secret i) b := by
    simpa using PrivateCoverage.signer_text scan use
  exact ⟨by simpa using PrivateCoverage.signer scan use,fun _ _ reading fragment =>
    SignerSpelling.excludes_iff.mp
      (SignerSpelling.substream (SignerSpelling.reading text reading) fragment)⟩

end SoraSwap.CodeC10Prefixes
