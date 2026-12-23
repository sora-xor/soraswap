/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmSequence
import SoraSwap.CodeC10PoolKeys

/-! Offline disclosure of a returned DLMM table and adjoining reads.
Scan every interval of the joined bytes for credentials and for the
paths and found values in the supplied market, holder and position
openings. Authentication and completeness of those openings belong
to the state replay. -/
namespace SoraSwap.CodeC10DlmmDisclosure
open CodeC10DlmmSequence (Bundle)
open CodeC10DlmmWitness (Evidence privateBytes)
open CodeC10Guest (Context setup result)
open CodeC10GuestDisclosure (Reads joined stream Returned)
open CodeC10GuestPrivacy (Fresh)
open CodeC10Region (Store Memory)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root)
open CodeC10IntervalOutput (Hidden)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Event Population)
open SigningFiles (Bytes)
open CredentialBinding (Uses)
open CurlRelease (Reading)

def check (bs : List Bundle) (positions : List Evidence) (c : Codecs) (keys : Credentials)
    {p : Population} (es : List (Event p)) (idle : List Nat) (texts : List String)
    (left right : Reads) (output : Option Store) : Option Bytes := do
  let w ← output
  let reads := joined left right w
  let raw := stream reads
  guard (reads.all Prod.fst && CodeC10Intervals.check c keys es idle texts raw &&
    CodeC10DlmmSequence.screen bs raw && CodeC10DlmmWitness.screen positions raw)
  return raw

structure Protected (bs : List Bundle) (positions : List Evidence) (c : Codecs)
    (keys : Credentials) {p : Population} (es : List (Event p)) (idle : List Nat)
    (texts : List String) (raw : Bytes) : Prop where
  credentials : CodeC10PoolKeys.Protected c keys es idle texts raw
  state : CodeC10DlmmSequence.Private bs raw
  position : ∀ e ∈ positions, ∀ pair, e.2 = some pair →
    Hidden (privateBytes pair.prior) raw ∧ Hidden (privateBytes pair.after) raw
  intervals : CodeC10Intervals.check c keys es idle texts raw = true

variable {bs : List Bundle} {positions : List Evidence} {p : Population}
  {es : List (Event p)} {c : Codecs} {keys : Credentials} {idle : List Nat}
  {texts : List String} {left right : Reads} {output : Option Store}
  {raw part view cut word : Bytes} {i : Nat} {ctx : Context} {r : Root}
  {bank : Bank} {m l : Memory} {fuel : Nat}

theorem accepted :
    check bs positions c keys es idle texts left right output = some raw ↔
    ∃ w, output = some w ∧ (∀ f ∈ joined left right w, f.1 = true) ∧
      raw = stream (joined left right w) ∧
      CodeC10Intervals.check c keys es idle texts raw = true ∧
      CodeC10DlmmSequence.Private bs raw ∧ CodeC10DlmmWitness.screen positions raw = true := by
  cases output with
  | none => simp [check]
  | some w =>
    simp only [check,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,guard,exists_eq_left']
    split <;> rename_i ok <;>
      simp only [Bool.and_eq_true,List.all_eq_true,CodeC10DlmmSequence.screened] at ok
    · obtain ⟨⟨⟨done,safe⟩,state⟩,pairs⟩ := ok
      constructor
      · rintro ⟨_,_,rfl⟩
        exact ⟨done,rfl,safe,state,pairs⟩
      · rintro ⟨_,rfl,_⟩
        exact ⟨(),rfl,rfl⟩
    · constructor
      · rintro ⟨_,h,_⟩; contradiction
      · rintro ⟨done,rfl,safe,state,pairs⟩
        exact (ok ⟨⟨⟨done,safe⟩,state⟩,pairs⟩).elim

theorem guest (ok : check bs positions c keys es idle texts left right output = some raw) :
    CodeC10GuestDisclosure.check c keys es idle texts left right output = some raw := by
  obtain ⟨w,out,done,bytes,safe,_⟩ := accepted.mp ok
  have scans := CodeC10Intervals.accepted.mp safe
  exact CodeC10GuestDisclosure.accepted.mpr ⟨w,out,
    (PrivateCoverage.scan_iff.mp (scans raw (by simp))).1,done,
    fun _ pre => (PrivateCoverage.scan_iff.mp (scans _ pre.isInfix)).2,bytes⟩

theorem protectedRead (ok : check bs positions c keys es idle texts left right output = some raw) :
    Protected bs positions c keys es idle texts raw := by
  obtain ⟨_,_,_,_,safe,state,pairs⟩ := accepted.mp ok
  have pass := guest ok
  obtain ⟨_,_,complete,_⟩ := CodeC10GuestDisclosure.accepted.mp pass
  exact ⟨⟨complete,fun _ pre _ use => CodeC10GuestDisclosure.secrets pass pre use,
      fun _ pre _ mem _ ne form => CodeC10GuestDisclosure.privateText pass pre mem ne form⟩,
    state,fun _ mem _ hit => CodeC10DlmmWitness.protectedBytes pairs mem hit,safe⟩

/-- Decoding can begin anywhere, including inside an escape. -/
theorem fragment (safe : Protected bs positions c keys es idle texts raw)
    (hit : List.IsInfix cut raw) : Protected bs positions c keys es idle texts cut := by
  have narrow : ∀ {ns}, Hidden ns raw → Hidden ns cut :=
    fun safe n mem _ h => safe n mem _ (h.trans hit)
  refine ⟨⟨safe.credentials.covered,?_,?_⟩,fun b mem x h => narrow (safe.state b mem x h),
    ?_,CodeC10Intervals.narrow safe.intervals hit⟩
  · intro part pre
    exact (CodeC10Intervals.safe safe.intervals (pre.isInfix.trans hit)).1
  · intro part pre t mem s ne form
    have absent := (CodeC10Intervals.safe safe.intervals (pre.isInfix.trans hit)).2 t mem s ne form
    exact ⟨absent _ _ .literal (by simp),absent _ _ .decoded (by simp)⟩
  · intro e mem pair h
    have pairSafe := safe.position e mem pair h
    exact ⟨narrow pairSafe.1,narrow pairSafe.2⟩

theorem earlier (ok : check bs positions c keys es idle texts left right output = some raw)
    (pre : List.IsPrefix cut raw) : Protected bs positions c keys es idle texts cut := by
  exact fragment (protectedRead ok) pre.isInfix

theorem signer (ok : check bs positions c keys es idle texts left right output = some raw)
    (hit : List.IsInfix cut raw) (seen : Reading cut view) (inside : List.IsInfix part view)
    (use : Uses es i ∨ i ∈ idle) (form : SignerSpelling.Spelling (p.secret i) word) :
    ¬List.IsInfix word part := by
  exact CodeC10Intervals.signer (protectedRead ok).intervals hit seen inside use form

theorem missing (use : Uses es i ∨ i ∈ idle)
    (gap : PrivateCoverage.includes c keys (p.secret i) = false) :
    check bs positions c keys es idle texts left right output = none := by
  cases ok : check bs positions c keys es idle texts left right output with
  | none => rfl
  | some raw =>
    have found := PrivateCoverage.includes_iff.mpr ((protectedRead ok).credentials.covered.2.1 i use)
    simp [gap] at found

theorem exposed (seen : Event.exposeKey i ∈ es ∨ Event.exposePassword i ∈ es) :
    check bs positions c keys es idle texts left right output = none := by
  cases ok : check bs positions c keys es idle texts left right output with
  | none => rfl
  | some raw =>
    have hidden := (protectedRead ok).credentials.covered.1 i
    exact (seen.elim hidden.1 hidden.2).elim

theorem interrupted {f : Bool × Bytes} (mem : f ∈ left ∨ f ∈ right) (bad : f.1 = false) :
    check bs positions c keys es idle texts left right output = none := by
  cases ok : check bs positions c keys es idle texts left right output with
  | none => rfl
  | some raw =>
    have pass := guest ok
    rw [CodeC10GuestDisclosure.interrupted mem bad] at pass
    contradiction

theorem leaked {w : Store}
    (sensitive : word ∈ bs.flatMap CodeC10DlmmSequence.needles ∨
      word ∈ positions.flatMap CodeC10DlmmWitness.needles)
    (hit : List.IsInfix cut (stream (joined left right w)))
    (seen : Reading cut view) (inside : List.IsInfix part view) (found : List.IsInfix word part) :
    check bs positions c keys es idle texts left right (some w) = none := by
  cases ok : check bs positions c keys es idle texts left right (some w) with
  | none => rfl
  | some raw =>
    obtain ⟨_,eq,_,rfl,_,state,pairs⟩ := accepted.mp ok
    cases Option.some.inj eq
    rcases sensitive with mem | mem
    · exact (CodeC10IntervalOutput.hidden.mp (CodeC10DlmmSequence.screened.mpr state)
        word mem _ hit _ _ seen inside found).elim
    · exact (CodeC10IntervalOutput.hidden.mp pairs word mem _ hit _ _ seen inside found).elim

theorem admitted (entry : r ∈ ctx.image.directory)
    (ok : check bs positions c keys es idle texts left right (result ctx r bank m fuel) = some raw) :
    Returned ctx r bank m fuel left right raw ∧ Protected bs positions c keys es idle texts raw := by
  exact ⟨CodeC10GuestDisclosure.returned entry (guest ok),protectedRead ok⟩

theorem unchanged {d} (init : setup ctx r bank = some d) (same : Fresh d m l) :
    check bs positions c keys es idle texts left right (result ctx r bank m fuel) =
      check bs positions c keys es idle texts left right (result ctx r bank l fuel) := by
  rw [CodeC10GuestPrivacy.returned init same fuel]

open CodePoolBundle (root)

theorem secured {files roles d} (pool : CodeC10PoolKeys.Secured files roles)
    (mem : ctx.image ∈ files) (owner : ctx.image.file.owner = CodePoolABI.owner)
    (method : CodePoolTable.Method) (init : setup ctx (root method) bank = some d)
    (same : Fresh d m l) (fuel : Nat) :
    check bs positions c keys es idle texts left right (result ctx (root method) bank m fuel) =
      check bs positions c keys es idle texts left right (result ctx (root method) bank l fuel) ∧
    ∀ raw, check bs positions c keys es idle texts left right
        (result ctx (root method) bank m fuel) = some raw →
      Returned ctx (root method) bank m fuel left right raw ∧
      Returned ctx (root method) bank l fuel left right raw ∧
      Protected bs positions c keys es idle texts raw := by
  have entry := (pool ctx mem owner method).2.1
  refine ⟨unchanged init same,?_⟩
  intro raw ok
  obtain ⟨first,safe⟩ := admitted entry ok
  rw [CodeC10GuestPrivacy.returned init same fuel] at ok
  exact ⟨first,(admitted entry ok).1,safe⟩

end SoraSwap.CodeC10DlmmDisclosure
