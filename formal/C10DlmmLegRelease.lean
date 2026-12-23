/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmLegPrivacy

/-! For a nonempty DLMM publication, require custody throughout
native execution, including between the legs of each transfer route.
The additional condition is equivalent to a physical balance bound
under the same linked history. The returned bytes are unchanged. -/
namespace DlmmLegRelease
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
open DlmmFlow (custodians Protected)
open CodeC10DlmmWitness (Evidence)
variable {root : StateRoot.Word} {es : List Evidence}

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row) (sources : List Source)
    (order : List (Option Channel)) (extra : List String)
    (root : StateRoot.Word) (es : List Evidence)
    (names : Names) (books : List Bundle) (m : Layout n) (ts : List Tagged) :=
  (DlmmBooks.release enc steps forms secrets idle texts ps c s bs rows sources order extra
    root es names books).filter fun _ => !bs.isEmpty && NativeCushion.check m (custodians c) ts

theorem accepted :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books m ts = some raw ↔
    DlmmBooks.release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books = some raw ∧ bs ≠ [] ∧ NativeCushion.check m (custodians c) ts := by
  simp [release,Option.filter_eq_some_iff]

theorem physical
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      m protect strict network p s.ledger w v steps ts bs ps rows) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books m ts = some raw ↔
    DlmmBooks.release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books = some raw ∧ bs ≠ [] ∧
    NativeCushion.Covered m (custodians c) s.ledger bs w.numeric.ledger ts := by
  rw [accepted]
  exact and_congr_right fun _ => and_congr_right fun active => NativeCushion.exact history active

theorem refused {coin : Ledger.Asset} {q : Fin n}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      m protect strict network p s.ledger w v steps ts bs ps rows)
    (split : ts = pre ++ post)
    (run : Iroha.replay (NativePosting.full pre) w.numeric.ledger = .ok l)
    (key : (coin,q) ∈ (custodians c).wallets)
    (low : l.amount (m.key coin q) < (NativeLegs.localState s.ledger bs pre).balance coin q) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books m ts = none := by
  cases eq : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books m ts with
  | none => rfl
  | some raw =>
    have ok := ((physical history).mp eq).2.2
    exact absurd (ok pre post split l run coin q key) (Nat.not_le_of_gt low)

structure Report (enc : Encoding) (chain : UInt16) (m : Layout n) (protect : Users)
    (strict : Bool) (network : Bytes) (p : Population) (w v : Store) (steps : List (Step p n))
    (ts : List Tagged) (bs : List (Batch n)) (ps : List Packet) (rows : List Row)
    (sources : List Source) (c : Manager n) (s z : State n) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (order : List (Option Channel))
    (raw : Bytes) (extra : List String) (db : StatePoint.Store) (fs : List Frame)
    (names : Names) (books : List Bundle) (os : List (Observation n)) (rs : List (Notice n)) : Prop where
  funded : NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
    protect strict network p s.ledger w v steps ts bs ps forms secrets
  published : Published chain bs rows raw
  replayed : NativeC10DlmmRead.replay c s bs rows sources = some (z,rs)
  final : z.ledger = ledger s.ledger steps
  settled : Settlement c s z bs rows sources rs raw
  observed : readAll bs rows sources = some os
  audited : Audited names c s z db fs books (rows.map Row.codec) os rs
  screened : DlmmLegPrivacy.Screened p steps forms secrets idle texts rows c s books fs rs raw extra ps order
  every : DlmmInFlight.Every m c s names db fs books os bs rows sources rs raw ts
    w.numeric.ledger v.numeric.ledger (ledger s.ledger steps)
  privacy : ∀ i j k, i ≤ (principal bs).length → DlmmLegCut.locate bs i = some (j,k) →
    DlmmLegPrivacy.Safe steps forms secrets idle texts chain bs rows c s books fs rs raw extra ps order i j k

theorem analyzed
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      m protect strict network p s.ledger w v steps ts bs ps rows)
    (active : bs ≠ []) (ready : Ready c s) (trust : trusted db fs) (roots : assumeRoots db fs books)
    (ok : DlmmBooks.release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) names books = some raw) :
    ∃ z os rs, Report enc chain m protect strict network p w v steps ts bs ps rows sources
      c s z forms secrets idle texts order raw extra db fs names books os rs := by
  obtain ⟨funded,pub,z,rs,os,run,final,settled,read,audit,privateOut⟩ :=
    DlmmBooks.secured history ready trust roots ok
  obtain ⟨creds,checked,_⟩ := DlmmBooks.accepted.mp ok
  simp only [DlmmBooks.check,read,Option.any_some] at checked
  have pass := (DlmmCredentials.accepted.mp (DlmmStorage.accepted.mp creds).1).1
  have all : DlmmLegPrivacy.Screened p steps forms secrets idle texts rows c s books fs rs raw extra ps order := by
    intro out hit
    obtain ⟨mask,opening,conf,other⟩ := privateOut out hit
    exact ⟨conf,mask,opening,other⟩
  exact ⟨z,os,rs,funded,pub,run,final,settled,read,audit,all,
    DlmmInFlight.every history active settled read audit roots checked,
    fun _ _ _ => DlmmLegPrivacy.secured history pub pass all⟩

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      m protect strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs) (roots : assumeRoots db fs books)
    (ok : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) names books m ts = some raw) :
    NativeCushion.Covered m (custodians c) s.ledger bs w.numeric.ledger ts ∧
    ∃ z os rs, Report enc chain m protect strict network p w v steps ts bs ps rows sources
      c s z forms secrets idle texts order raw extra db fs names books os rs ∧
    ∀ pre post, ts = pre ++ post →
      ∃ l j k r row src a t u f b o x,
        NativeLegs.Cut m s.ledger (ledger s.ledger steps) w.numeric.ledger v.numeric.ledger l pre post bs ∧
        DlmmInFlight.Point m c s names db fs books os bs rows sources rs raw ts pre l j k r row src a t u f b o x ∧
        Protected names m c a t u f b row.codec o x r k l ∧
        DlmmLegPrivacy.Safe steps forms secrets idle texts chain bs rows c s books fs rs raw extra
          ps order (selected pre).length j k := by
  obtain ⟨pass,active,safe⟩ := accepted.mp ok
  obtain ⟨z,os,rs,report⟩ := analyzed history active ready trust roots pass
  refine ⟨(NativeCushion.exact history active).mp safe,z,os,rs,report,?_⟩
  intro pre post split
  obtain ⟨l,cut,j,k,r,row,src,a,t,u,f,b,o,x,point⟩ := report.every pre post split
  exact ⟨l,j,k,r,row,src,a,t,u,f,b,o,x,cut,point,point.backing safe,
    report.privacy _ _ _ cut.count point.location⟩

open Lean in
run_elab do
  for name in #[`DlmmLegRelease.accepted,
      `DlmmLegRelease.physical,
      `DlmmLegRelease.refused,
      `DlmmLegRelease.analyzed,
      `DlmmLegRelease.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmLegRelease
