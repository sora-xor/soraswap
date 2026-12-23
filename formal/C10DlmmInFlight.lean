/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmFlow

/-! Join any physical cut to a single chronological DLMM receipt,
its position and pool openings, and its authenticated principal book. -/
namespace DlmmInFlight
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
open DlmmFlow (Attribution Protected custodians)
open NativeC10WriterStream (Secured)
open DlmmLegCut (At locate)

structure Point (m : Layout n) (c : Manager n) (s : State n) (names : Names)
    (db : StatePoint.Store) (fs : List Frame) (books : List Bundle)
    (os : List (Observation n)) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (rs : List (Notice n)) (raw : Bytes) (ts pre : List Tagged)
    (l : Iroha.Ledger) (j k : Nat) (r : Notice n) (row : Row) (src : Source)
    (a t : State n) (u : StatePoint.Store) (f : Frame) (b : Bundle)
    (o : Observation n) (x : Call n) : Prop where
  location : locate bs (selected pre).length = some (j,k)
  leg : At bs (selected pre).length j k (batch x)
  notice : rs[j]? = some r
  receipt : rows[j]? = some row
  source : sources[j]? = some src
  read : NativeC10DlmmRead.readOne (batch x) row src = some o
  policy : NativeC10DlmmRead.policy n row = some o.policy
  signer : Secured row r.ticket raw
  active : x.inv.ops ≠ []
  paid : DlmmLegHistory.Row names c s db fs books (rows.map Row.codec) os bs
    j r a t u f b row.codec o x
  book : NativeLegs.localState s.ledger bs pre = DlmmFlow.amount a x k
  assignment : Attribution m c a t x r k l pre
  backing : NativeCushion.check m (custodians c) ts →
    Protected names m c a t u f b row.codec o x r k l
  exact : NativeScope.agrees m (track bs (DlmmNativeLegs.scope c)) pre →
    DlmmNativeLegs.Balances names m c a t u f b row.codec o x r k l

def Located (m : Layout n) (c : Manager n) (s : State n) (names : Names)
    (db : StatePoint.Store) (fs : List Frame) (books : List Bundle)
    (os : List (Observation n)) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (rs : List (Notice n)) (raw : Bytes) (ts pre : List Tagged)
    (l : Iroha.Ledger) :=
  ∃ j k r row src a t u f b o x,
    Point m c s names db fs books os bs rows sources rs raw ts pre l j k r row src a t u f b o x

theorem located (settled : Settlement c s z bs rows sources rs raw)
    (read : readAll bs rows sources = some os)
    (audit : Audited names c s z db fs books (rows.map Row.codec) os rs)
    (roots : assumeRoots db fs books)
    (checked : verify names c s (StatePoint.commitment db) (fs.map project) books (rows.map Row.codec) os)
    (nonempty : bs ≠ []) (eq : ts = pre ++ post)
    (bound : (selected pre).length ≤ (principal bs).length)
    (move : NativeLegs.Movement m (NativeLegs.localState s.ledger bs pre) l pre) :
    Located m c s names db fs books os bs rows sources rs raw ts pre l := by
  obtain ⟨j,k,location⟩ := DlmmLegCut.existsAt nonempty bound
  obtain ⟨p,cut⟩ := DlmmLegCut.accepted.mp location
  have index := (List.getElem?_eq_some_iff.mp cut.row).choose
  rw [settled.shape.1] at index
  have hit : rs[j]? = some rs[j] := List.getElem?_eq_getElem index
  obtain ⟨a,t,u,f,b,codec,o,x,paid⟩ := DlmmLegHistory.indexed audit.chain roots checked
    (NativeC10DlmmRead.length read).2.2 hit
  obtain ⟨rfl,_,book⟩ := DlmmLegHistory.inside paid settled.amounts.actual cut
  obtain ⟨_,_,p,row,src,atBatch,atRow,atSource,actual,safe,_⟩ := settled.each j _ hit
  cases Option.some.inj (atBatch.symm.trans paid.posted)
  have key := paid.key
  rw [List.getElem?_map,atRow,Option.map_some] at key
  cases Option.some.inj key
  obtain ⟨_,_,_,atBatch,other,srcEq,restore⟩ := DlmmStorage.observed read paid.obs
  cases Option.some.inj (atRow.symm.trans other)
  cases Option.some.inj (atSource.symm.trans srcEq)
  cases Option.some.inj (paid.posted.symm.trans atBatch)
  have agree : NativeLegs.localState s.ledger bs pre = DlmmFlow.amount a x k := book
  rw [agree] at move
  exact ⟨j,k,_,row,src,a,t,u,f,b,o,x,location,cut,hit,atRow,atSource,restore,
    (NativeC10DlmmRead.observed restore).1,safe,actual.active,paid,agree,
    DlmmFlow.attributed paid.entry move,DlmmFlow.guarded paid.entry move eq,
    fun pass => DlmmNativeLegs.balances paid.entry ((NativeLegs.agreement move).mp pass)⟩

def Every (m : Layout n) (c : Manager n) (s : State n) (names : Names)
    (db : StatePoint.Store) (fs : List Frame) (books : List Bundle)
    (os : List (Observation n)) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (rs : List (Notice n)) (raw : Bytes) (ts : List Tagged)
    (first last : Iroha.Ledger) (final : Ledger.State n) :=
  ∀ pre post, ts = pre ++ post →
    ∃ l, NativeLegs.Cut m s.ledger final first last l pre post bs ∧
      Located m c s names db fs books os bs rows sources rs raw ts pre l

theorem every (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    m protect strict network p s.ledger w v steps ts bs ps rows) (active : bs ≠ [])
    (settled : Settlement c s z bs rows sources rs raw)
    (read : readAll bs rows sources = some os)
    (audit : Audited names c s z db fs books (rows.map Row.codec) os rs)
    (roots : assumeRoots db fs books)
    (checked : verify names c s (StatePoint.commitment db) (fs.map project) books (rows.map Row.codec) os) :
    Every m c s names db fs books os bs rows sources rs raw ts
      w.numeric.ledger v.numeric.ledger (ledger s.ledger steps) := by
  intro pre post eq
  obtain ⟨l,cut⟩ := NativeLegs.atCut history active eq
  exact ⟨l,cut,located settled read audit roots checked active eq cut.count cut.amounts⟩

open Lean in
run_elab do
  for name in #[`DlmmInFlight.located,
      `DlmmInFlight.every] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmInFlight
