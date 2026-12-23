/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestPrivacy
import SoraSwap.CodeC10Prefixes

/-! An offline disclosure check for a returned table and adjoining
readbacks. Check their concatenation, including every prefix, so neither
a record boundary nor an incomplete escape resets the scanner. -/
namespace SoraSwap.CodeC10GuestDisclosure
open CodeC10Guest (Context result setup execute top)
open CodeC10Region (Store Memory inside)
open CodeC10MemoryView (delivered)
open CodeC10GuestPrivacy (Fresh)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Event Population)
open SigningFiles (Bytes)
open MultiSigner (Step events)
open CodeC10Prefixes (Safe)

abbrev Reads := List (Bool × Bytes)

def contents (w : Store) : Bytes :=
  (List.range (w.range.stop - w.range.start)).map fun j => ⟨w.byteAt j⟩

def joined (left right : Reads) (w : Store) := left ++ (true,contents w)::right

def stream (reads : Reads) := (reads.map Prod.snd).flatten

def check (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (left right : Reads) (output : Option Store) :
    Option Bytes := do
  let w ← output
  let reads := joined left right w
  if PrivateCoverage.ready c k es idle texts &&
      CodeC10Prefixes.read c k CodeC10Scan.start reads then some (stream reads)
  else none

variable {p : Population} {c : Codecs} {k : Credentials} {es : List (Event p)}
  {idle : List Nat} {texts : List String} {left right : Reads} {output : Option Store}
  {raw : Bytes} {ctx : Context} {r : Root} {b : Bank} {m l : Memory} {n : Nat}

theorem recorded {z : CodeC10Region.Region} {i : Nat} (hit : inside z i) :
    (contents (delivered z m))[i-z.start]? = some ⟨m i⟩ := by
  have h := hit
  simp [inside] at h
  have a : i - z.start < z.stop - z.start := by omega
  have eq : z.start + (i-z.start) = i := by omega
  simp [contents,delivered,a,eq,hit]

theorem accepted : check c k es idle texts left right output = some raw ↔
    ∃ w, output = some w ∧ PrivateCoverage.Complete c k es idle texts ∧
      (∀ f ∈ joined left right w, f.1 = true) ∧
      (∀ bs, List.IsPrefix bs raw → ClientEcho.Projection.passed c k [(true,bs)] = true) ∧
      raw = stream (joined left right w) := by
  cases output with
  | none => simp [check]
  | some w =>
    simp only [check,Option.bind_eq_bind,Option.bind_some,Option.some.injEq]
    split <;> rename_i cond
    · rw [Bool.and_eq_true,PrivateCoverage.ready_iff,CodeC10Prefixes.accepted,
        CodeC10Prefixes.all_iff] at cond
      constructor
      · intro eq
        cases Option.some.inj eq
        exact ⟨w,rfl,cond.1,cond.2.1,cond.2.2,rfl⟩
      · rintro ⟨_,rfl,_,_,_,rfl⟩; rfl
    · constructor
      · intro eq; contradiction
      · rintro ⟨_,rfl,ok,reads,prefixes,rfl⟩
        exact False.elim (cond (Bool.and_eq_true_iff.mpr ⟨PrivateCoverage.ready_iff.mpr ok,
          (CodeC10Prefixes.accepted _ _).mpr ⟨reads,CodeC10Prefixes.all_iff.mpr prefixes⟩⟩))

theorem interrupted {f : Bool × Bytes} (mem : f ∈ left ∨ f ∈ right) (bad : f.1 = false) :
    check c k es idle texts left right output = none := by
  cases h : check c k es idle texts left right output with
  | none => rfl
  | some raw =>
    obtain ⟨w,_,_,good,_⟩ := accepted.mp h
    have hit : f ∈ joined left right w := List.mem_append.mpr (mem.imp_right (List.mem_cons_of_mem _))
    have done := good f hit
    rw [bad] at done
    contradiction

theorem scanned (ok : check c k es idle texts left right output = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) :
    PrivateCoverage.scan c k es idle texts [(true,bs)] = true := by
  obtain ⟨_,_,complete,_,prefixes,_⟩ := accepted.mp ok
  exact PrivateCoverage.scan_iff.mpr ⟨complete,prefixes bs earlier⟩

theorem secrets (ok : check c k es idle texts left right output = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) {i : Nat}
    (use : CredentialBinding.Uses es i ∨ i ∈ idle) :
    PrivateCoverage.Protected (p.secret i) bs ∧
      ∀ view part, CurlRelease.Reading bs view → List.IsInfix part view →
        ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part := by
  have pass := scanned ok earlier
  have text : PrivateRecordPrivacy.TextSafe (p.secret i) bs := by
    simpa using PrivateCoverage.signer_text pass use
  exact ⟨by simpa using PrivateCoverage.signer pass use,fun _ _ reading fragment =>
    SignerSpelling.excludes_iff.mp
      (SignerSpelling.substream (SignerSpelling.reading text reading) fragment)⟩

theorem privateText (ok : check c k es idle texts left right output = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) {t s : String} (hit : t ∈ texts)
    (nonempty : s ≠ "")
    (form : s = t ∨ s = c.jsonEscape t ∨ s = c.urlQuote t ∨ s = c.base64 t) :
    ¬ List.IsInfix (ClientEcho.utf8 s) bs ∧
      ¬ List.IsInfix (ClientEcho.utf8 s) (OutputEscapes.decode bs) := by
  simpa using PrivateCoverage.sensitive (scanned ok earlier) hit nonempty form

theorem unchanged {d} (init : setup ctx r b = some d) (same : Fresh d m l) :
    check c k es idle texts left right (result ctx r b m n) =
      check c k es idle texts left right (result ctx r b l n) := by
  rw [CodeC10GuestPrivacy.returned init same n]

theorem source {q : Nat} {xs : List (Step p q)} {initial : Ledger.State q}
    {policy : PostedHistory.Policy q} {model : WriterAmounts.Model q}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick q)}
    (audit : SourceAudit.Reviewed policy model ticks initial xs)
    (ok : check c k (events xs) idle texts left right output = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) : Safe p xs initial bs c idle texts := by
  exact ⟨by simpa using CodeLogProtection.protectedStream audit (scanned ok earlier),
    fun _ use => secrets ok earlier use⟩

/-- The scanned table is the one in the final machine memory. Each
result byte has a checked index, including in multiword products. -/
def Returned (ctx : Context) (r : Root) (b : Bank) (m : Memory) (n : Nat)
    (left right : Reads) (raw : Bytes) :=
  ∃ d u slot, setup ctx r b = some d ∧ execute ctx r b m n = some u ∧
    u.space.frames = [slot] ∧ slot.desc = d ∧
    CodeC10FrameReturn.Released (top := top ctx.gas)
      ctx.image u.trail d slot.writes u.regs .returned ∧
    raw = stream left ++ contents (delivered d.results u.space.mem) ++ stream right ∧
    ∀ i, inside d.results i →
      raw[(stream left).length + (i-d.results.start)]? = some ⟨u.space.mem i⟩

theorem returned (entry : r ∈ ctx.image.directory)
    (ok : check c k es idle texts left right (result ctx r b m n) = some raw) :
    Returned ctx r b m n left right raw := by
  obtain ⟨w,pass,_,_,_,rfl⟩ := accepted.mp ok
  obtain ⟨d,u,slot,init,ran,fs,eq,done,rfl⟩ := CodeC10Guest.released entry pass
  have parts : ∀ w, stream (joined left right w) =
      stream left ++ (contents w ++ stream right) := by
    intro w
    simp only [joined,stream,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons]
  refine ⟨d,u,slot,init,ran,fs,eq,done,by rw [parts,List.append_assoc],?_⟩
  intro i hit
  rw [parts,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left]
  · exact recorded hit
  · simp [contents,delivered]
    simp [inside] at hit
    omega

def Disclosure (files : List CodeC10Policy.Loaded) :=
  ∀ {ctx : Context} {r : Root} {b : Bank} {m : Memory} {n : Nat}
    {q : Nat} {p : Population} {xs : List (Step p q)} {initial : Ledger.State q}
    {policy : PostedHistory.Policy q} {model : WriterAmounts.Model q}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick q)}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String}
    {left right : Reads} {raw : Bytes},
    ctx.image ∈ files → r ∈ ctx.image.directory →
    SourceAudit.Reviewed policy model ticks initial xs →
    check c k (events xs) idle texts left right (result ctx r b m n) = some raw →
      Returned ctx r b m n left right raw ∧
      PrivateCoverage.Complete c k (events xs) idle texts ∧
      (∀ f ∈ left ++ right, f.1 = true) ∧
      ∀ bs, List.IsPrefix bs raw → Safe p xs initial bs c idle texts

theorem disclosure (files : List CodeC10Policy.Loaded) : Disclosure files := by
  intro ctx r b m n q p xs initial policy model ticks c k idle texts left right raw _ entry audit ok
  obtain ⟨_,_,complete,good,_⟩ := accepted.mp ok
  refine ⟨returned entry ok,complete,?_,fun _ earlier => source audit ok earlier⟩
  intro f mem
  exact good f (List.mem_append.mpr ((List.mem_append.mp mem).imp_right (List.mem_cons_of_mem _)))

end SoraSwap.CodeC10GuestDisclosure
