/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestCalls
import SoraSwap.CodeC10GuestDisclosure

/-! Check an ordered stream of readbacks and guest returns offline.
The scanner never restarts between two tables or around an ordinary
read. Positions in the stream count bytes, even within escapes. -/
namespace SoraSwap.CodeC10GuestSequence
open CodeC10GuestCalls (Invocation)
open CodeC10Guest (setup execute result release)
open CodeC10GuestDisclosure (Reads contents stream Returned)
open CodeC10GuestPrivacy (Fresh)
open CodeC10Region (Store Memory inside)
open CodeC10MemoryView (delivered)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Event Population)
open SigningFiles (Bytes)
open MultiSigner (Step events)
open CodeC10Prefixes (Safe)

inductive Part where
  | read (ok : Bool) (data : Bytes)
  | guest (j : Invocation)

def project : Part → Bool × Bytes
  | .read ok data => (ok,data)
  | .guest j => match j.done with
    | some w => (true,contents w)
    | none => (false,[])

def records (xs : List Part) : Reads := xs.map project

def bytes (xs : List Part) : Bytes := stream (records xs)

def check (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (xs : List Part) : Option Bytes :=
  let reads := records xs
  if PrivateCoverage.ready c k es idle texts &&
      CodeC10Prefixes.read c k CodeC10Scan.start reads then some (stream reads)
  else none

variable {p : Population} {c : Codecs} {k : Credentials} {es : List (Event p)}
  {idle : List Nat} {texts : List String} {xs ys left right : List Part}
  {raw data : Bytes} {j : Invocation} {w : Store}

/-- The admission conditions also apply to an empty stream or a stream
of readbacks alone. Every guest part must have an actual result. -/
theorem accepted : check c k es idle texts xs = some raw ↔
    PrivateCoverage.Complete c k es idle texts ∧
    (∀ ok data, Part.read ok data ∈ xs → ok = true) ∧
    (∀ j, Part.guest j ∈ xs → ∃ w, j.done = some w) ∧
    (∀ bs, List.IsPrefix bs raw → ClientEcho.Projection.passed c k [(true,bs)] = true) ∧
    raw = bytes xs := by
  have success : (∀ f ∈ records xs, f.1 = true) ↔
      (∀ ok data, Part.read ok data ∈ xs → ok = true) ∧
      (∀ j, Part.guest j ∈ xs → ∃ w, j.done = some w) := by
    constructor
    · intro h
      refine ⟨fun _ _ mem => h _ (List.mem_map_of_mem mem),?_⟩
      intro j mem
      have done := h (project (.guest j)) (List.mem_map_of_mem mem)
      rw [project] at done
      split at done <;> try contradiction
      exact ⟨_,by assumption⟩
    · rintro ⟨reads,guests⟩ f mem
      obtain ⟨part,hit,rfl⟩ := List.mem_map.mp mem
      cases part with
      | read ok data => exact reads ok data hit
      | guest j =>
        obtain ⟨w,done⟩ := guests j hit
        rw [project,done]
  simp only [check]
  split <;> rename_i cond
  · rw [Bool.and_eq_true,PrivateCoverage.ready_iff,CodeC10Prefixes.accepted,
      success,CodeC10Prefixes.all_iff] at cond
    constructor
    · intro eq
      cases Option.some.inj eq
      exact ⟨cond.1,cond.2.1.1,cond.2.1.2,cond.2.2,rfl⟩
    · rintro ⟨_,_,_,_,rfl⟩
      rfl
  · constructor
    · intro eq; contradiction
    · rintro ⟨ok,reads,guests,prefixes,rfl⟩
      exact False.elim (cond (Bool.and_eq_true_iff.mpr ⟨PrivateCoverage.ready_iff.mpr ok,
        (CodeC10Prefixes.accepted _ _).mpr
          ⟨success.mpr ⟨reads,guests⟩,CodeC10Prefixes.all_iff.mpr prefixes⟩⟩))

theorem failedRead (hit : Part.read false data ∈ xs) :
    check c k es idle texts xs = none := by
  cases h : check c k es idle texts xs with
  | none => rfl
  | some raw =>
    have falseEq := (accepted.mp h).2.1 _ _ hit
    contradiction

theorem failedGuest (hit : Part.guest j ∈ xs) (failed : j.done = none) :
    check c k es idle texts xs = none := by
  cases h : check c k es idle texts xs with
  | none => rfl
  | some raw =>
    obtain ⟨_,done⟩ := (accepted.mp h).2.2.1 _ hit
    rw [failed] at done
    contradiction

/-- Focus on any one occurrence, including a repeated invocation.
The entire sequence is checked under the same credential policy. -/
theorem focus :
    check c k es idle texts (left ++ .guest j :: right) =
      CodeC10GuestDisclosure.check c k es idle texts (records left) (records right) j.done := by
  cases done : j.done with
  | none => exact failedGuest (by simp) done
  | some w =>
    simp only [check,records,List.map_append,List.map_cons,project,done,
      CodeC10GuestDisclosure.check,CodeC10GuestDisclosure.joined,Option.bind_eq_bind,Option.bind_some]
    rfl

theorem returned (entry : j.root ∈ j.image.directory)
    (ok : check c k es idle texts (left ++ .guest j :: right) = some raw) :
    Returned j.ctx j.root j.regs j.mem j.steps (records left) (records right) raw := by
  rw [focus] at ok
  exact CodeC10GuestDisclosure.returned entry ok

/-- Each success identifies the final memory and each result byte at
its offset in the full output. This position calculation requires no
entry-membership premise. The stronger release certificate is above. -/
def Located (j : Invocation) (offset : Nat) (raw : Bytes) :=
  ∃ d u, setup j.ctx j.root j.regs = some d ∧
    execute j.ctx j.root j.regs j.mem j.steps = some u ∧
    j.done = some (delivered d.results u.space.mem) ∧
    ∀ i, inside d.results i →
      raw[offset + (i-d.results.start)]? = some ⟨u.space.mem i⟩

theorem located (ok : check c k es idle texts (left ++ .guest j :: right) = some raw) :
    Located j (bytes left).length raw := by
  rw [focus] at ok
  obtain ⟨w,done,_,_,_,eq⟩ := CodeC10GuestDisclosure.accepted.mp ok
  have pass := done
  simp only [Invocation.done,result,bind,Option.bind_eq_some_iff] at pass
  obtain ⟨d,init,u,ran,close⟩ := pass
  rw [release] at close
  split at close <;> try contradiction
  split at close <;> try contradiction
  cases Option.some.inj close
  refine ⟨d,u,init,Option.bind_eq_some_iff.mpr ⟨d,init,ran⟩,done,?_⟩
  intro i hit
  rw [eq]
  simp only [CodeC10GuestDisclosure.joined,bytes,stream,List.map_append,List.map_cons,
    List.flatten_append,List.flatten_cons]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left]
  · exact CodeC10GuestDisclosure.recorded hit
  · simp [contents,delivered]
    simp [inside] at hit
    omega

theorem indexed (ok : check c k es idle texts xs = some raw)
    {t : Nat} (hit : xs[t]? = some (.guest j)) :
    Located j (bytes (xs.take t)).length raw := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have pieces := List.take_append_drop t xs
  rw [List.drop_eq_getElem_cons lt,eq] at pieces
  exact located (right := xs.drop (t+1)) (by rw [pieces]; exact ok)

theorem scanned (ok : check c k es idle texts xs = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) :
    PrivateCoverage.scan c k es idle texts [(true,bs)] = true := by
  obtain ⟨complete,_,_,prefixes,_⟩ := accepted.mp ok
  exact PrivateCoverage.scan_iff.mpr ⟨complete,prefixes bs earlier⟩

theorem secrets (ok : check c k es idle texts xs = some raw)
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

theorem privateText (ok : check c k es idle texts xs = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) {t s : String} (hit : t ∈ texts)
    (nonempty : s ≠ "")
    (form : s = t ∨ s = c.jsonEscape t ∨ s = c.urlQuote t ∨ s = c.base64 t) :
    ¬ List.IsInfix (ClientEcho.utf8 s) bs ∧
      ¬ List.IsInfix (ClientEcho.utf8 s) (OutputEscapes.decode bs) := by
  simpa using PrivateCoverage.sensitive (scanned ok earlier) hit nonempty form

theorem source {q : Nat} {steps : List (Step p q)} {initial : Ledger.State q}
    {policy : PostedHistory.Policy q} {model : WriterAmounts.Model q}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick q)}
    (audit : SourceAudit.Reviewed policy model ticks initial steps)
    (ok : check c k (events steps) idle texts xs = some raw)
    {bs : Bytes} (earlier : List.IsPrefix bs raw) : Safe p steps initial bs c idle texts := by
  exact ⟨by simpa using CodeLogProtection.protectedStream audit (scanned ok earlier),
    fun _ use => secrets ok earlier use⟩

/-- Ordinary reads are fixed. Each invocation may vary the old stack
and reserved result bytes independently, also when a later step fails. -/
inductive SamePart : Part → Part → Prop where
  | read {ok data} : SamePart (.read ok data) (.read ok data)
  | guest {j : Invocation} {m : Memory} :
      (∀ d, setup j.ctx j.root j.regs = some d → Fresh d j.mem m) →
      SamePart (.guest j) (.guest {j with mem := m})

theorem samePart {a b : Part} (same : SamePart a b) : project a = project b := by
  cases same with
  | read => rfl
  | @guest j m good =>
    have eq : j.done = ({j with mem := m} : Invocation).done := by
      cases init : setup j.ctx j.root j.regs with
      | none => simp only [Invocation.done,result,init,Option.bind_eq_bind,Option.bind_none]
      | some d => exact CodeC10GuestPrivacy.returned init (good d init) j.steps
    simp only [project,eq]

inductive Same : List Part → List Part → Prop where
  | nil : Same [] []
  | cons {a b xs ys} : SamePart a b → Same xs ys → Same (a::xs) (b::ys)

theorem sameRecords (same : Same xs ys) : records xs = records ys := by
  induction same with
  | nil => rfl
  | cons first _ ih =>
    simp only [records,List.map_cons,samePart first]
    exact congrArg (_ :: ·) ih

theorem unchanged (same : Same xs ys) :
    check c k es idle texts xs = check c k es idle texts ys := by
  rw [check,check,sameRecords same]

/-- For a reviewed history, every accepted output both gives byte
positions for each return and protects every prefix of the joint stream. -/
def Disclosure (files : List CodeC10Policy.Loaded) :=
  ∀ {q : Nat} {p : Population} {steps : List (Step p q)} {initial : Ledger.State q}
    {policy : PostedHistory.Policy q} {model : WriterAmounts.Model q}
    {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick q)}
    {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String}
    {xs : List Part} {raw : Bytes},
    (∀ j, Part.guest j ∈ xs → j.image ∈ files ∧ j.root ∈ j.image.directory) →
    SourceAudit.Reviewed policy model ticks initial steps →
    check c k (events steps) idle texts xs = some raw →
      PrivateCoverage.Complete c k (events steps) idle texts ∧
      (∀ ok data, Part.read ok data ∈ xs → ok = true) ∧
      (∀ t j, xs[t]? = some (.guest j) → Located j (bytes (xs.take t)).length raw) ∧
      (∀ left right j, xs = left ++ .guest j :: right →
        Returned j.ctx j.root j.regs j.mem j.steps (records left) (records right) raw) ∧
      ∀ bs, List.IsPrefix bs raw → Safe p steps initial bs c idle texts

theorem disclosure (files : List CodeC10Policy.Loaded) : Disclosure files := by
  intro q p steps initial policy model ticks c k idle texts xs raw entries audit ok
  obtain ⟨complete,reads,_⟩ := accepted.mp ok
  refine ⟨complete,reads,fun _ _ hit => indexed ok hit,?_,fun _ earlier => source audit ok earlier⟩
  intro left right j eq
  subst xs
  exact returned (entries j (by simp)).2 ok

end SoraSwap.CodeC10GuestSequence
