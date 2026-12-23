/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Capture
import SoraSwap.LineDecoding

/-!
Composition of the C10 stream checks. The raw view concatenates directly.
For the decoded view a trailing partial escape may consume bytes of the
next trace. Retain up to eleven input bytes and resume decoding there.
The published fields, argument frame and their interleaving each have
their own boundary.
-/
namespace SoraSwap.CodeC10Boundary
open CodeC10Privacy (Channel Packet chunks stream Checked projected)
open ClientEcho (Credentials utf8 Covered)
open ClientEcho.Projection (maximum passed)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open SeedEcho.Projection (base64 lower)
open OutputEscapes (decode next unicode)
open MultiSigner (Step Row journal ledger events)
open SignerTimeline (Population Event)
open PrivateCoverage (scan)

variable {a b : Bytes} {c : Codecs} {k : Credentials}

private theorem unit_append (x y : Bytes) (enough : 5 ≤ x.length) :
    OutputEscapes.unit (x ++ y) = OutputEscapes.unit x := by
  rcases x with _ | ⟨u,_ | ⟨_,_ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩⟩⟩ <;> try contradiction
  by_cases h : u = 117
  · subst u
    rfl
  · simp [OutputEscapes.unit,h]

private theorem unicode_append (x y : Bytes) (enough : 11 ≤ x.length) :
    unicode (x ++ y) = unicode x ∧ (unicode x).1 ≤ x.length := by
  have fit : 5 ≤ x.length := by omega
  unfold unicode
  rw [unit_append x y fit,List.take_append_of_le_length fit,List.drop_append_of_le_length fit]
  cases OutputEscapes.unit x with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some n =>
    dsimp only
    split
    · exact ⟨rfl,fit⟩
    · cases h : x.drop 5 with
      | nil => simp at h; omega
      | cons u rest =>
        by_cases slash : u = 92
        · subst u
          have len := congrArg List.length h
          simp only [List.length_drop,List.length_cons] at len
          rw [List.cons_append]
          simp only [unit_append rest y (by omega)]
          cases OutputEscapes.unit rest with
          | none => exact ⟨trivial,fit⟩
          | some lo =>
            dsimp only
            split
            · exact ⟨trivial,enough⟩
            · exact ⟨trivial,fit⟩
        · simp [slash,fit]

private theorem next_append (u : UInt8) (x y : Bytes) (ok : ¬ (u = 92 ∧ x.length < 11)) :
    next u (x ++ y) = next u x ∧ (next u x).1 ≤ x.length := by
  unfold next
  split
  · rename_i slash
    have enough : 11 ≤ x.length := Nat.le_of_not_lt fun h => ok ⟨slash,h⟩
    cases x with
    | nil => contradiction
    | cons b bs =>
      simp only [List.cons_append,List.head?_cons,Option.bind_some]
      cases OutputEscapes.short b with
      | none => exact unicode_append (b :: bs) y enough
      | some v => exact ⟨rfl,by simp⟩
  · exact ⟨rfl,Nat.zero_le _⟩

/-- Already decoded bytes and a raw suffix starting at a possible escape.
    The longest recognized escape consists of two six-byte Unicode units. -/
def split : Bytes → Bytes × Bytes
  | [] => ([],[])
  | u :: xs =>
    if u = 92 ∧ xs.length < 11 then ([],u :: xs)
    else
      let tail := split (xs.drop (next u xs).1)
      ((next u xs).2 ++ tail.1,tail.2)
termination_by xs => xs.length
decreasing_by simp; omega

theorem restart (x : Bytes) :
    (split x).2.length ≤ 11 ∧ List.IsSuffix (split x).2 x ∧
    ∀ y, decode (x ++ y) = (split x).1 ++ decode ((split x).2 ++ y) := by
  cases x with
  | nil => simp [split]
  | cons u xs =>
    rw [split]
    by_cases short : u = 92 ∧ xs.length < 11
    · rw [ite_eq_left short]
      exact ⟨by simp; omega,⟨[],rfl⟩,fun _ => rfl⟩
    · rw [ite_eq_right short]
      obtain ⟨size,suffix,ih⟩ := restart (xs.drop (next u xs).1)
      refine ⟨size,suffix.trans ((List.drop_suffix _ xs).trans (List.suffix_cons u xs)),?_⟩
      intro y
      obtain ⟨step,fit⟩ := next_append u xs y short
      rw [List.cons_append,LineDecoding.decode_cons,step,List.drop_append_of_le_length fit,ih]
      exact (List.append_assoc ..).symm
termination_by x.length
decreasing_by simp; omega

theorem emitted (x : Bytes) : List.IsPrefix (split x).1 (decode x) := by
  refine ⟨decode (split x).2,?_⟩
  simpa using ((restart x).2.2 []).symm

def Selected (c : Codecs) (k : Credentials) (key : SigningBoundary.Seed) :=
  ∃ t, ClientEcho.Seed c k t ∧ SigningKeys.Projection.parse .secret t = some key

/-- Use the scanner's exact nonempty token variants and the four seed
    checks. Only the hexadecimal comparison folds ASCII case. -/
inductive Forbidden (c : Codecs) (k : Credentials) : (UInt8 → UInt8) → Bytes → Prop where
  | text {t} : Covered c k t → Forbidden c k id (utf8 t)
  | raw {key} : Selected c k key → Forbidden c k id key.val
  | unpadded {key} : Selected c k key → Forbidden c k id (base64 key.val).dropLast
  | envelope {key} : Selected c k key → Forbidden c k id (base64 (SigningBoundary.der key))
  | hex {key} : Selected c k key → Forbidden c k lower (CanonicalRequest.hex key.val)

def Clean (c : Codecs) (k : Credentials) (x : Bytes) :=
  ∀ f needle, Forbidden c k f needle → ¬ List.IsInfix needle (x.map f)

/-- A match must use at least one byte from each side to cross the join. -/
def Separate (c : Codecs) (k : Credentials) (x y : Bytes) :=
  ∀ f needle, Forbidden c k f needle → ∀ l r : Bytes,
    l ≠ [] → r ≠ [] → needle = l ++ r →
    List.IsSuffix l (x.map f) → ¬ List.IsPrefix r (y.map f)

theorem clean_append :
    Clean c k (a ++ b) ↔ Clean c k a ∧ Clean c k b ∧ Separate c k a b := by
  unfold Clean Separate
  simp only [List.map_append,List.infix_append_iff]
  constructor
  · intro ok
    exact ⟨fun f n hit found => ok f n hit (.inl found),
      fun f n hit found => ok f n hit (.inr (.inl found)),
      fun f n hit l r _ _ eq L R => ok f n hit (.inr (.inr ⟨l,r,eq,L,R⟩))⟩
  · rintro ⟨left,right,apart⟩ f n hit (found | found | ⟨l,r,eq,L,R⟩)
    · exact left f n hit found
    · exact right f n hit found
    · by_cases x : l = []
      · rw [x,List.nil_append] at eq
        exact right f n hit (eq.symm ▸ R.isInfix)
      by_cases y : r = []
      · rw [y,List.append_nil] at eq
        exact left f n hit (eq.symm ▸ L.isInfix)
      exact apart f n hit l r x y eq L R

def Safe (c : Codecs) (k : Credentials) (x : Bytes) :=
  x.length ≤ maximum ∧ Clean c k x ∧ Clean c k (decode x)

theorem fields_iff (fields : List (Bool × Bytes)) (good : ∀ f ∈ fields, f.1 = true) :
    passed c k fields = true ↔ Safe c k (fields.map Prod.snd).flatten := by
  rw [ClientEcho.passed_iff]
  let raw := (fields.map Prod.snd).flatten
  constructor
  · rintro ⟨_,bound,strings,keys⟩
    have protectedKey {key} (h : Selected c k key) :
        SeedEcho.Safe key raw ∧ SeedEcho.Safe key (decode raw) := by
      obtain ⟨t,chosen,parse⟩ := h
      exact keys t chosen key parse
    have both (f needle) (hit : Forbidden c k f needle) :
        ¬ List.IsInfix needle (raw.map f) ∧
        ¬ List.IsInfix needle ((decode raw).map f) := by
      cases hit with
      | text covered =>
        rw [List.map_id,List.map_id]
        exact strings _ covered
      | raw h =>
        rw [List.map_id,List.map_id]
        exact ⟨(protectedKey h).1.1,(protectedKey h).2.1⟩
      | unpadded h =>
        rw [List.map_id,List.map_id]
        exact ⟨(protectedKey h).1.2.1,(protectedKey h).2.2.1⟩
      | envelope h =>
        rw [List.map_id,List.map_id]
        exact ⟨(protectedKey h).1.2.2.1,(protectedKey h).2.2.2.1⟩
      | hex h => exact ⟨(protectedKey h).1.2.2.2,(protectedKey h).2.2.2.2⟩
    exact ⟨bound,fun f n h => (both f n h).1,fun f n h => (both f n h).2⟩
  · rintro ⟨bound,raw,decoded⟩
    have plain (x : Bytes) (ok : Clean c k x) {needle} (h : Forbidden c k id needle) :
        ¬ List.IsInfix needle x := by
      simpa only [List.map_id] using ok _ _ h
    have key (x : Bytes) (ok : Clean c k x) {seed} (h : Selected c k seed) :
        SeedEcho.Safe seed x := by
      exact ⟨plain x ok (.raw h),plain x ok (.unpadded h),plain x ok (.envelope h),ok _ _ (.hex h)⟩
    refine ⟨?_,bound,fun _ h => ⟨plain _ raw (.text h),plain _ decoded (.text h)⟩,?_⟩
    · exact good
    · exact fun t picked _ parsed => ⟨key _ raw ⟨t,picked,parsed⟩,key _ decoded ⟨t,picked,parsed⟩⟩

theorem passed_iff (ch : Channel) (ps : List Packet) :
    passed c k (chunks ch ps) = true ↔ Safe c k (stream ch ps) := by
  exact fields_iff _ (by simp [chunks])

/-- The right side must be decoded with the pending suffix. A forbidden
    string can appear wholly in that new output, even when the right side
    passed its own scan. The raw length bound also applies to the pair. -/
def Join (c : Codecs) (k : Credentials) (x y : Bytes) :=
  let tail := decode ((split x).2 ++ y)
  x.length + y.length ≤ maximum ∧ Separate c k x y ∧
    Clean c k tail ∧ Separate c k (split x).1 tail

theorem safe_append (left : Safe c k a) (right : Safe c k b) :
    Safe c k (a ++ b) ↔ Join c k a b := by
  have pre : Clean c k (split a).1 :=
    fun f n h found => left.2.2 f n h (found.trans ((emitted a).map f).isInfix)
  rw [Safe,List.length_append,(restart a).2.2 b,clean_append,clean_append]
  simp only [Join,left.2.1,right.2.1,pre,true_and]

/-- If no escape changes meaning at the join, only actual suffix/prefix
    matches on the two views and the size limit remain. -/
theorem stable (left : Safe c k a) (right : Safe c k b)
    (same : decode (a ++ b) = decode a ++ decode b) :
    Join c k a b ↔ a.length + b.length ≤ maximum ∧ Separate c k a b ∧
      Separate c k (decode a) (decode b) := by
  rw [← safe_append left right,Safe,List.length_append,same,clean_append,clean_append]
  simp only [left.2.1,right.2.1,left.2.2,right.2.2,true_and]

theorem settled (none : (split a).2 = []) (b : Bytes) :
    decode (a ++ b) = decode a ++ decode b := by
  have first : decode a = (split a).1 := by
    simpa [none,OutputEscapes.decode,OutputEscapes.run] using (restart a).2.2 []
  rw [(restart a).2.2 b,none,List.nil_append,first]

variable {p : Population} {es fs : List (Event p)} {idle : List Nat}
  {texts : List String} {ch : Channel} {ps qs : List Packet}

theorem stream_append (ch : Channel) (ps qs : List Packet) :
    stream ch (ps ++ qs) = stream ch ps ++ stream ch qs := by
  simp only [stream,chunks,List.flatMap_append,List.map_append,List.flatten_append]

theorem scan_append (left : scan c k es idle texts (chunks ch ps) = true)
    (right : scan c k fs idle texts (chunks ch qs) = true) :
    scan c k (es ++ fs) idle texts (chunks ch (ps ++ qs)) = true ↔
      Join c k (stream ch ps) (stream ch qs) := by
  rw [scan,Bool.and_eq_true,passed_iff] at left right ⊢
  have ready : PrivateCoverage.ready c k (es ++ fs) idle texts = true := by
    have L := left.1
    have R := right.1
    simp only [PrivateCoverage.ready,List.all_append,Bool.and_eq_true] at L R ⊢
    exact ⟨⟨⟨L.1.1,R.1.1⟩,L.1.2⟩,L.2⟩
  simp only [ready,true_and,stream_append,safe_append left.2 right.2]

variable {n : Nat} {s : Ledger.State n} {xs ys : List (Step p n)}
  {names : CodePublicFrame.Names n} {l r : List (List String)}

theorem journal_append (s : Ledger.State n) (xs ys : List (Step p n)) :
    journal s (xs ++ ys) = journal s xs ++ journal (ledger s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | observe _ => exact ih s
    | invoke x =>
      change journal s (.invoke x :: (xs ++ ys)) = journal s (.invoke x :: xs) ++
        journal (ledger (Ledger.commit x.inv.auth s x.inv.ops) xs) ys
      simp only [journal,Ledger.commit]
      cases Ledger.run x.inv.auth s x.inv.ops <;> simp [ih]

def packets (names : CodePublicFrame.Names n) (s : Ledger.State n)
    (xs : List (Step p n)) (extra : List (List String)) :=
  projected names ((journal s xs).map Row.op) extra

theorem checks :
    Checked c k idle texts names s xs l = true ↔
      ∀ ch, scan c k (events xs) idle texts (chunks ch (packets names s xs l)) = true := by
  rw [Checked,List.all_eq_true]
  exact ⟨fun h channel => h channel (by cases channel <;> decide),fun h channel _ => h channel⟩

/-- The suffix starts at the ledger left by the prefix. The first metadata
    list must have exactly one row per posted operation, so zipWith cannot
    borrow a row from the second trace. -/
theorem checked_append (count : l.length = (journal s xs).length)
    (left : Checked c k idle texts names s xs l = true)
    (right : Checked c k idle texts names (ledger s xs) ys r = true) :
    Checked c k idle texts names s (xs ++ ys) (l ++ r) = true ↔
      ∀ ch, Join c k (stream ch (packets names s xs l))
        (stream ch (packets names (ledger s xs) ys r)) := by
  have parts : packets names s (xs ++ ys) (l ++ r) =
      packets names s xs l ++ packets names (ledger s xs) ys r := by
    have size : ((journal s xs).map Row.op).length = l.length := by simp [count]
    simp only [packets,projected,journal_append,List.map_append,List.zipWith_append size]
  have ev : events (xs ++ ys) = events xs ++ events ys := List.filterMap_append
  rw [checks,parts,ev]
  exact forall_congr' fun channel =>
    scan_append ((checks.mp left) channel) ((checks.mp right) channel)

open CodeC10Events (Admitted observed service)
open CodePublicFrame (Names extra)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)

/-- The joint capture and audit remain explicit. Two separate history
    audits need not establish the signer policy for their concatenation.
    Splitting the observed packets itself requires no ledger replay. -/
def Composes (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α : Type} {p : Population} {s : Ledger.State n} {xs ys : List (Step p n)}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
    {first last : List (CodeC10Events.Event α String)} {names : Names n}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String},
    m.entries = bundle → m.functions = AssetBindings.all → SourceAudit.Reviewed d m ticks s (xs ++ ys) →
    Admitted files (first ++ last) → CodeC10Capture.Capture d m ticks s (xs ++ ys) (first ++ last) →
    CodePublicLog.Normal names d.resolve ((journal s (xs ++ ys)).map Row.op)
      ((first ++ last).map service) →
    (∀ ch, scan c k (events xs) idle texts (chunks ch (first.map observed)) = true) →
    (∀ ch, scan c k (events ys) idle texts (chunks ch (last.map observed)) = true) →
    let joined := ∀ ch, Join c k (stream ch (first.map observed)) (stream ch (last.map observed))
    (Checked c k idle texts names s (xs ++ ys) (((first ++ last).map service).map extra) = true ↔
      joined) ∧
    (joined → ∀ ch,
      let bytes := stream ch ((first ++ last).map observed)
      CodeLogProtection.Safe p (xs ++ ys) s bytes c texts ∧
      ∀ i, CredentialBinding.Uses (events (xs ++ ys)) i ∨ i ∈ idle →
        PrivateCoverage.Protected (p.secret i) bytes ∧ PrivateRecordPrivacy.TextSafe (p.secret i) bytes)

theorem composes {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
    (ok : CodeC10Coverage.Verified files bundle table) : Composes files bundle := by
  intro n α p s xs ys d m ticks first last names c k idle texts entries functions audit valid
    capture normal left right joined
  subst bundle
  have aligned := CodeC10Capture.alignment ok functions audit valid capture
  have same := CodeC10Privacy.canonical (names := names) ok valid aligned normal
  have criterion : Checked c k idle texts names s (xs ++ ys)
      (((first ++ last).map service).map extra) = true ↔ joined := by
    rw [checks,packets,same,List.map_append]
    have ev : events (xs ++ ys) = events xs ++ events ys := List.filterMap_append
    rw [ev]
    exact forall_congr' fun channel => scan_append (left channel) (right channel)
  exact ⟨criterion,fun h => (CodeC10Privacy.result ok audit valid aligned normal
    (criterion.mpr h)).2.2⟩

end SoraSwap.CodeC10Boundary
