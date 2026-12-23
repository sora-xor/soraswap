/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterCuts
import C10NativeScope

/-!
Confidentiality at native receipt boundaries. The scanner sees each
whole output before a reader chooses a suffix and a prefix, joins
them, and optionally decodes the result. Signed argument protection
here concerns the captured response. Credentials and selected text
also cover the native channels and the screened channel order.
-/
namespace CustodyPrivacy
open SoraSwap
open NativeC10WriterHistory (Linked Published Bound)
open NativeC10Stream (Row Receipt)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open ClientEcho (Credentials Covered utf8)
open ResponseTokens (Codecs)
open CurlRelease (Reading)
open CredentialBinding (Uses)
open WriterCredentials (output outputs Closed Confidential)
open WriterCuts (Cut)
open NativeScope (Scope release)
open AssetIntent (Ticket)
open List (IsPrefix IsSuffix IsInfix)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w mid v : Store} {s : Ledger.State n}
  {steps pre post : List (Step p n)} {ts left right : List Tagged} {bs : List (Batch n)}
  {ps front back : List Packet} {rows : List Row} {i : Nat} {g : Scope n}
  {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {raw x y a b out view part : Bytes}

def reads (rows : List Row) :=
  CodeC10Slices.captured (rows.flatMap fun r => r.policy.reads)

theorem joined (suffix : IsSuffix x a) (beginning : IsPrefix y b) : IsInfix (x ++ y) (a ++ b) := by
  obtain ⟨l,rfl⟩ := suffix
  obtain ⟨r,rfl⟩ := beginning
  exact ⟨l,r,by simp [List.append_assoc]⟩

theorem channels (pub : Published chain bs rows raw) (split : ps = front ++ back)
    (i : Nat) (ch : Option Channel) :
    output raw ps ch =
      output (reads (rows.take i)) front ch ++ output (reads (rows.drop i)) back ch := by
  cases ch with
  | none =>
    change raw = reads (rows.take i) ++ reads (rows.drop i)
    have eq : raw = reads rows := pub.captured.symm
    conv => lhs; rw [eq,← List.take_append_drop i rows]
    simp only [reads,CodeC10Slices.captured,List.flatMap_append,List.map_append,List.flatten_append]
  | some ch =>
    simp only [split,output,CodeC10Privacy.stream,CodeC10Privacy.chunks,
      List.flatMap_append,List.map_append,List.flatten_append]

/-- Global and receipt-local credential checks include all declared
nonempty spellings and texts, even for a login unused by this receipt. -/
structure Excluded (c : Codecs) (k : Credentials) (texts : List String) (part : Bytes) : Prop where
  credential : ∀ word, Covered c k word → ¬IsInfix (utf8 word) part
  password : ∀ user pwd, k.login = some (user,pwd) → pwd ≠ "" → ¬IsInfix (utf8 pwd) part
  sensitive : ∀ t ∈ texts, ∀ u ∈ ResponseTokens.forms c t, u ≠ "" → ¬IsInfix (utf8 u) part

theorem excluded {es : List (Event p)}
    (checked : CodeC10Intervals.check c secrets es idle texts out = true)
    (hit : IsInfix x out) (read : Reading x view) (piece : IsInfix part view) :
    Excluded c secrets texts part := by
  refine ⟨fun _ word => CodeC10Intervals.covered checked hit read piece word,
    fun _ _ login ne => CodeC10Intervals.password checked hit read piece login ne,?_⟩
  intro t mem u form ne
  simp only [ResponseTokens.forms,List.mem_cons,List.not_mem_nil,or_false] at form
  exact (CodeC10Intervals.safe checked hit).2 t mem u ne form _ _ read piece

def Selected (pre post : List (Step p n)) (idle : List Nat) (rows : List Row) (i k : Nat) :=
  Uses (events pre) k ∨ Uses (events post) k ∨ k ∈ idle ∨
    ∃ r, (r ∈ rows.take i ∨ r ∈ rows.drop i) ∧ k ∈ r.policy.idle

structure Guarded (pre post : List (Step p n)) (c : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (i : Nat) (x : Bytes) : Prop where
  keys : ∀ k, Selected pre post idle rows i k → PrivateCoverage.Protected (p.secret k) x
  spellings : ∀ view part, Reading x view → IsInfix part view →
    ∀ k, Selected pre post idle rows i k → ∀ word,
      SignerSpelling.Spelling (p.secret k) word → ¬IsInfix word part
  overall : ∀ view part, Reading x view → IsInfix part view → Excluded c secrets texts part
  each : ∀ view part, Reading x view → IsInfix part view →
    ∀ r, r ∈ rows.take i ∨ r ∈ rows.drop i →
      Excluded r.policy.forms r.policy.credentials r.policy.texts part

private theorem member {r : Row} (mem : r ∈ rows.take i ∨ r ∈ rows.drop i) : r ∈ rows := by
  simpa only [List.take_append_drop] using List.mem_append.mpr mem

/-- A crossing can start or finish at the boundary itself. Decoding
takes place after joining the two ranges, even for a split escape. -/
def Crossing (pre post : List (Step p n)) (c : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (i : Nat) (a b : Bytes) :=
  ∀ x y, IsSuffix x a → IsPrefix y b →
    Guarded pre post c secrets idle texts rows i (x ++ y)

theorem crossing
    (pass : release enc s steps c secrets idle texts ps rows order layout bs ts g = some raw)
    (stepsEq : steps = pre ++ post) (all : Confidential p (events steps) c secrets idle texts rows out)
    (screened : out ∈ outputs raw ps order) (eq : out = a ++ b) (i : Nat) :
    Crossing pre post c secrets idle texts rows i a b := by
  obtain ⟨global,perRow⟩ :=
    (WriterCredentials.accepted.mp (Option.filter_eq_some_iff.mp pass).1).2.2 out screened
  intro x y last first
  have hit : IsInfix (x ++ y) out := eq.symm ▸ joined last first
  have protectedKey (k) (selected : Selected pre post idle rows i k) :=
    all.keys k (by
      rw [stepsEq,WriterCredentials.concat,WriterCredentials.split]
      rcases selected with preKey|postKey|idleKey|⟨r,mem,key⟩
      · exact .inl (.inl preKey)
      · exact .inl (.inr postKey)
      · exact .inr (.inl idleKey)
      · exact .inr (.inr ⟨r,member mem,key⟩)) _ hit
  exact ⟨fun k chosen => (protectedKey k chosen).1,
    fun _ _ read part k chosen => (protectedKey k chosen).2 _ _ read part,
    fun _ _ read part => excluded global hit read part,
    fun _ _ read part r mem => excluded (perRow r (member mem)) hit read part⟩

structure Arguments (r : Row) (t : Ticket) (part : Bytes) : Prop where
  text : ∀ k value, (k,value) ∈ t.args → ¬IsInfix (utf8 value) part
  encoded : ∀ k value, (k,value) ∈ t.args → ∀ form ∈ ResponseTokens.forms r.policy.forms value,
    form ≠ "" → ¬IsInfix (utf8 form) part
  wire : ∀ j : Nat, j < (r.call.1.regs 11).toNat → ∀ packet,
    CodeC10WriterFields.atSlot r.call.1 j = some packet → ¬IsInfix packet part
  request : ∀ frame ∈ CodeC10WriterPrivacy.frames r.run.p.sha t,
    frame ≠ [] → ¬IsInfix frame part
  metadata : ∀ name ∈ CodeC10WriterPrivacy.names, ∀ value, t.fields name = some value →
    ∀ form ∈ ResponseTokens.forms r.policy.forms value, form ≠ "" → ¬IsInfix (utf8 form) part

theorem arguments {r : Row} {t : Ticket}
    (h : NativeC10WriterStream.Secured r t raw)
    (hit : IsInfix x raw) (read : Reading x view) (piece : IsInfix part view) :
    Arguments r t part := by
  have fields := h.full.arguments
  refine ⟨fun _ _ arg => fields.text arg hit read piece,?_,
    fun _ lt _ loaded => fields.wire lt loaded hit read piece,?_,?_⟩
  · intro _ _ arg form chosen ne
    simp only [ResponseTokens.forms,List.mem_cons,List.not_mem_nil,or_false] at chosen
    exact fields.encoded arg ne chosen hit read piece
  · intro frame mem ne
    exact h.full.request.binary frame mem ne frame List.mem_cons_self _ hit _ _ read piece
  · intro name mem value field form chosen ne
    exact h.full.request.strings name mem value field form chosen ne
      _ List.mem_cons_self _ hit _ _ read piece

/-- A receipt keeps the approved batch at the same local index.
Its signed arguments remain hidden even in fragments crossing into
receipts on the opposite side of the cut. -/
def Signed (chain : UInt16) (bs : List (Batch n)) (rows : List Row) (a b : Bytes) :=
  ∀ (j : Nat) r, rows[j]? = some r →
    ∃ batch tr t, bs[j]? = some batch ∧ Receipt r tr t ∧ Bound chain batch r t ∧
      ∀ x y, IsSuffix x a → IsPrefix y b → ∀ view part,
        Reading (x ++ y) view → IsInfix part view → Arguments r t part

theorem signed (pub : Published chain bs rows raw) (eq : raw = a ++ b) (i : Nat) :
    Signed chain (bs.take i) (rows.take i) a b ∧ Signed chain (bs.drop i) (rows.drop i) a b := by
  have seen {x y : Bytes} (last : IsSuffix x a) (first : IsPrefix y b) :
      IsInfix (x ++ y) raw := eq.symm ▸ joined last first
  constructor
  · intro j r hit
    rw [List.getElem?_take] at hit
    split at hit
    · rename_i lt
      obtain ⟨batch,tr,t,atBatch,receipt,bound,h⟩ := pub.each j r hit
      exact ⟨batch,tr,t,by rw [List.getElem?_take,ite_eq_left lt,atBatch],receipt,bound,
        fun _ _ last first _ _ => arguments h (seen last first)⟩
    · contradiction
  · intro j r hit
    rw [List.getElem?_drop] at hit
    obtain ⟨batch,tr,t,atBatch,receipt,bound,h⟩ := pub.each (i+j) r hit
    exact ⟨batch,tr,t,by rw [List.getElem?_drop,atBatch],receipt,bound,
      fun _ _ last first _ _ => arguments h (seen last first)⟩

theorem orderedReads
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w v steps ts bs ps rows) :
    reads rows = rows.flatMap Row.bytes := by
  induction history with
  | nil => rfl
  | cons record net released bound more ih =>
    unfold reads at ih ⊢
    simp only [List.flatMap_cons,CodeC10Slices.captured,List.map_append,List.flatten_append]
    have eq := released.reads.2
    unfold CodeC10Slices.captured at ih eq
    rw [ih,eq]

structure Secured (pre post : List (Step p n)) (c : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (chain : UInt16) (bs : List (Batch n))
    (ps front back : List Packet) (rows : List Row) (i : Nat)
    (raw : Bytes) (order : List (Option Channel)) : Prop where
  closed : Closed (events pre) ∧ Closed (events post)
  packets : let count := ((bs.take i).flatMap Batch.ops).length
    ps.take count = front ∧ ps.drop count = back
  before : reads (rows.take i) = (rows.take i).flatMap Row.bytes
  after : reads (rows.drop i) = (rows.drop i).flatMap Row.bytes
  channels : ∀ ch, let a := output (reads (rows.take i)) front ch
    let b := output (reads (rows.drop i)) back ch
    output raw ps ch = a ++ b ∧ Crossing pre post c secrets idle texts rows i a b
  ordered : ∀ l r, order = l ++ r → Crossing pre post c secrets idle texts rows i
    (l.flatMap (output raw ps)) (r.flatMap (output raw ps))
  arguments : let a := reads (rows.take i)
    let b := reads (rows.drop i)
    Signed chain (bs.take i) (rows.take i) a b ∧ Signed chain (bs.drop i) (rows.drop i) a b

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w v steps ts bs ps rows)
    (pass : release enc s steps c secrets idle texts ps rows order layout bs ts g = some raw)
    (cut : Cut enc chain layout protect strict network p s w v steps ts bs ps rows
      i pre post left right mid front back) :
    Secured pre post c secrets idle texts chain bs ps front back rows i raw order := by
  obtain ⟨_,pub,all,_⟩ := NativeScope.secured history pass
  have join := channels pub cut.packetsEq i
  refine ⟨?_,cut.packets,orderedReads cut.before,orderedReads cut.after,?_,?_,
    signed pub (join none) i⟩
  · have closed := (all _ (WriterCredentials.included none)).closed
    rw [cut.stepsEq,WriterCredentials.concat] at closed
    simp only [Closed,List.mem_append,not_or] at closed
    exact ⟨fun k => ⟨(closed k).1.1,(closed k).2.1⟩,fun k => ⟨(closed k).1.2,(closed k).2.2⟩⟩
  · intro ch
    have mem := WriterCredentials.included (raw := raw) (ps := ps) (order := order) ch
    exact ⟨join ch,crossing pass cut.stepsEq (all _ mem) mem (join ch) i⟩
  · intro l r split
    have mem : order.flatMap (output raw ps) ∈ outputs raw ps order := by simp [outputs]
    exact crossing pass cut.stepsEq (all _ mem) mem (by rw [split,List.flatMap_append]) i

theorem everyCut
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w v steps ts bs ps rows)
    (pass : release enc s steps c secrets idle texts ps rows order layout bs ts g = some raw)
    (i : Nat) :
    ∃ pre post left right mid front back,
      Cut enc chain layout protect strict network p s w v steps ts bs ps rows
        i pre post left right mid front back ∧
      Secured pre post c secrets idle texts chain bs ps front back rows i raw order := by
  obtain ⟨pre,post,left,right,mid,front,back,cut⟩ := WriterCuts.boundary history i
  exact ⟨pre,post,left,right,mid,front,back,cut,secured history pass cut⟩

/-- An echo at a specified observed boundary forces rejection,
without assuming which response the release would return. -/
theorem refused {k : Nat} {word : Bytes}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w v steps ts bs ps rows)
    (cut : Cut enc chain layout protect strict network p s w v steps ts bs ps rows
      i pre post left right mid front back)
    (ch : Option Channel)
    (last : IsSuffix x (output (reads (rows.take i)) front ch))
    (first : IsPrefix y (output (reads (rows.drop i)) back ch))
    (read : Reading (x ++ y) view) (piece : IsInfix part view)
    (chosen : Selected pre post idle rows i k)
    (spelling : SignerSpelling.Spelling (p.secret k) word) (echo : IsInfix word part) :
    release enc s steps c secrets idle texts ps rows order layout bs ts g = none := by
  cases pass : release enc s steps c secrets idle texts ps rows order layout bs ts g with
  | none => rfl
  | some raw =>
    have h := ((secured history pass cut).channels ch).2 _ _ last first
    exact (h.spellings _ _ read piece k chosen word spelling echo).elim

open Lean in
run_elab do
  for name in #[`CustodyPrivacy.joined, `CustodyPrivacy.channels, `CustodyPrivacy.excluded,
      `CustodyPrivacy.crossing, `CustodyPrivacy.arguments, `CustodyPrivacy.signed,
      `CustodyPrivacy.orderedReads, `CustodyPrivacy.secured, `CustodyPrivacy.everyCut,
      `CustodyPrivacy.refused] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CustodyPrivacy
