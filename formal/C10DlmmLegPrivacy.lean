/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmInFlight
import C10CustodyPrivacy

/-! Split principal packet streams even inside a routed swap. Captured
reads divide at the start of the enclosing receipt. The signer history
can split anywhere.
The join precedes decoding and can straddle a split escape. -/
namespace DlmmLegPrivacy
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged selected)
open MultiSigner (Step ledger events Call)
open PostedHistory (Batch batch)
open CodeC10Privacy (Packet Channel)
open CodeC10ReturnAccess (Source)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open NativeC10DlmmRead (readAll)
open NativeC10DlmmReceipt (Settlement)
open LiquidityPosted (Manager State Ready)
open CodeC10DlmmWitness (Frame trusted project privateBytes)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmSequence (Bundle Audited assumeRoots Entry verify)
open DlmmReturn (Notice)
open DlmmVerify (Observation)
open DlmmSeries (principal)
open NativeScope (Scope track Exact Slice Settled)
open WriterCredentials (output outputs Confidential)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts pre post : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s z : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}
  {raw : Bytes} {extra : List String} {db : StatePoint.Store} {fs : List Frame}
  {names : Names} {books : List Bundle} {ks : List StateCell.Codec}
  {os : List (Observation n)} {rs : List (Notice n)} {l : Iroha.Ledger}
  {i j k : Nat} {a t : State n} {o : Observation n} {r : Notice n} {x : Call n}
  {u : StatePoint.Store} {f : Frame} {b : Bundle} {codec : StateCell.Codec}

open List (IsInfix IsSuffix IsPrefix)
open CodeC10IntervalOutput (Hidden)
open CustodyPrivacy (reads Selected Guarded joined excluded Signed)
variable {left right : List (Step p n)} {out a₁ a₂ : Bytes}

def HiddenBook (c : Manager n) (s : State n) (books : List Bundle) (fs : List Frame)
    (rows : List Row) (rs : List (Notice n)) (raw out : Bytes) (extra : List String) :=
  CodeC10DlmmSequence.Private books out ∧ Hidden (DlmmBooks.initialNames c s) out ∧
  DlmmCredentials.Private rows rs raw out extra ∧
  ∀ f ∈ fs, ∀ pair, f.2 = some pair →
    Hidden (privateBytes pair.prior) out ∧ Hidden (privateBytes pair.after) out

theorem smaller {needles : List Bytes} (ok : Hidden needles out) (hit : IsInfix a₁ out) :
    Hidden needles a₁ :=
  fun _ mem _ part => ok _ mem _ (part.trans hit)

theorem inherited (safe : HiddenBook c s books fs rows rs raw out extra) (hit : IsInfix a₁ out) :
    HiddenBook c s books fs rows rs raw a₁ extra := by
  refine ⟨fun _ mem _ listed => smaller (safe.1 _ mem _ listed) hit,
    smaller safe.2.1 hit,?_,?_⟩
  · intro idx r nr
    obtain ⟨row,atRow,secure,fields⟩ := safe.2.2.1 idx r nr
    refine ⟨row,atRow,secure,?_⟩
    intro key chosen value arg
    obtain ⟨txt,i,v,packet,installed,eq,hide⟩ := fields key chosen value arg
    exact ⟨smaller txt hit,i,v,packet,installed,eq,smaller hide hit⟩
  · intro frame mem pair h
    obtain ⟨before,after⟩ := safe.2.2.2 frame mem pair h
    exact ⟨smaller before hit,smaller after hit⟩

def Crossing (left right : List (Step p n)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (j : Nat)
    (c : Manager n) (s : State n) (books : List Bundle) (fs : List Frame)
    (rs : List (Notice n)) (raw : Bytes) (extra : List String) (a₁ a₂ : Bytes) :=
  ∀ x y, IsSuffix x a₁ → IsPrefix y a₂ →
    Guarded left right forms secrets idle texts rows j (x ++ y) ∧
    HiddenBook c s books fs rows rs raw (x ++ y) extra

theorem crossing
    (pass : WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order = some raw)
    (split : steps = left ++ right)
    (all : Confidential p (events steps) forms secrets idle texts rows out)
    (privateOut : HiddenBook c s books fs rows rs raw out extra)
    (screened : out ∈ outputs raw ps order) (eq : out = a₁ ++ a₂) (j : Nat) :
    Crossing left right forms secrets idle texts rows j c s books fs rs raw extra a₁ a₂ := by
  obtain ⟨global,perRow⟩ := (WriterCredentials.accepted.mp pass).2.2 out screened
  have member {r : Row} (mem : r ∈ rows.take j ∨ r ∈ rows.drop j) : r ∈ rows := by
    simpa only [List.take_append_drop] using List.mem_append.mpr mem
  intro x y last first
  have hit : IsInfix (x ++ y) out := eq.symm ▸ joined last first
  have key (k) (sel : Selected left right idle rows j k) :=
    all.keys k (by
      rw [split,WriterCredentials.concat,WriterCredentials.split]
      rcases sel with before|after|other|⟨r,mem,chosen⟩
      · exact .inl (.inl before)
      · exact .inl (.inr after)
      · exact .inr (.inl other)
      · exact .inr (.inr ⟨r,member mem,chosen⟩)) _ hit
  exact ⟨⟨fun k sel => (key k sel).1,fun _ _ read part k sel => (key k sel).2 _ _ read part,
    fun _ _ read part => excluded global hit read part,
    fun _ _ read part r mem => excluded (perRow r (member mem)) hit read part⟩,
    inherited privateOut hit⟩

def Screened (p : Population) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (rows : List Row)
    (c : Manager n) (s : State n) (books : List Bundle) (fs : List Frame)
    (rs : List (Notice n)) (raw : Bytes) (extra : List String) (ps : List Packet)
    (order : List (Option Channel)) :=
  ∀ out ∈ outputs raw ps order, Confidential p (events steps) forms secrets idle texts rows out ∧
    HiddenBook c s books fs rows rs raw out extra

structure Safe (steps : List (Step p n)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (chain : UInt16) (bs : List (Batch n))
    (rows : List Row) (c : Manager n) (s : State n) (books : List Bundle) (fs : List Frame)
    (rs : List (Notice n)) (raw : Bytes) (extra : List String) (ps : List Packet)
    (order : List (Option Channel)) (i j k : Nat) : Prop where
  offset : i = DlmmLegCut.start bs j + k
  count : ps.length = (principal bs).length
  actual : (ps.take i).length = i
  signed : let a := reads (rows.take j)
           let b := reads (rows.drop j)
           Signed chain (bs.take j) (rows.take j) a b ∧ Signed chain (bs.drop j) (rows.drop j) a b
  privacy : ∀ left right, steps = left ++ right →
    WriterCredentials.Closed (events left) ∧ WriterCredentials.Closed (events right) ∧
    (∀ ch, let a := output (reads (rows.take j)) (ps.take i) ch
           let b := output (reads (rows.drop j)) (ps.drop i) ch
           output raw ps ch = a ++ b ∧
           Crossing left right forms secrets idle texts rows j c s books fs rs raw extra a b) ∧
    ∀ l r, order = l ++ r →
      Crossing left right forms secrets idle texts rows j c s books fs rs raw extra
        (l.flatMap (output raw ps)) (r.flatMap (output raw ps))

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      m protect strict network p s.ledger w v steps ts bs ps rows)
    (pub : Published chain bs rows raw)
    (pass : WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order = some raw)
    (all : Screened p steps forms secrets idle texts rows c s books fs rs raw extra ps order)
    (bound : i ≤ (principal bs).length)
    (pos : DlmmLegCut.locate bs i = some (j,k)) :
    Safe steps forms secrets idle texts chain bs rows c s books fs rs raw extra ps order i j k := by
  obtain ⟨_,leg⟩ := DlmmLegCut.accepted.mp pos
  have count : ps.length = (principal bs).length := WriterCuts.packetCount history
  have join := CustodyPrivacy.channels pub (List.take_append_drop i ps).symm j
  refine ⟨leg.offset,count,by rw [List.length_take,count,Nat.min_eq_left bound],
    CustodyPrivacy.signed pub (join none) j,?_⟩
  intro left right signerSplit
  have closed := (all _ (WriterCredentials.included none)).1.closed
  rw [signerSplit,WriterCredentials.concat] at closed
  simp only [WriterCredentials.Closed,List.mem_append,not_or] at closed
  refine ⟨fun k => ⟨(closed k).1.1,(closed k).2.1⟩,fun k => ⟨(closed k).1.2,(closed k).2.2⟩,?_,?_⟩
  · intro ch
    have mem := WriterCredentials.included (raw := raw) (ps := ps) (order := order) ch
    exact ⟨join ch,crossing pass signerSplit (all _ mem).1 (all _ mem).2 mem (join ch) j⟩
  · intro l r split
    have mem : order.flatMap (output raw ps) ∈ outputs raw ps order := by simp [outputs]
    exact crossing pass signerSplit (all _ mem).1 (all _ mem).2 mem (by rw [split,List.flatMap_append]) j

open Lean in
run_elab do
  for name in #[`DlmmLegPrivacy.smaller,
      `DlmmLegPrivacy.inherited,
      `DlmmLegPrivacy.crossing,
      `DlmmLegPrivacy.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmLegPrivacy
