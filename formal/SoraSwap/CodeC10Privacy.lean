/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Recording
import SoraSwap.CodeLogProtection

/-!
The observer sees successful principal writes. Canonical identity spelling
and the transfer scope and registration metadata are explicit. Both the
ordered writes and those extra fields are recoverable. For content checks
scan each capture mode separately, since deleting or duplicating fields
can create new matches across boundaries.
-/
namespace SoraSwap.CodeC10Privacy
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Admitted service observed expand)
open CodeC10Recording (Aligned recorded)
open CodePublicFrame (Names extra render reader)
open CodePublicLog (Normal reconstruct)
open CodeLogProtection (Safe)
open AssetInstruction (Resolution)
open MultiSigner (Row Step journal events ledger)
open Ledger (State Op)
open PrivateCoverage (Protected scan)
open ClientEcho (Credentials utf8)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open SignerTimeline (Population)
open SourceAudit (Reviewed fromModel)
open SourceBatch (Tick)
open AssetIntent (Ticket)

abbrev Packet := AssetAccess.Op × Option (CodeC10Launch.Packet String)

inductive Channel where
  | publication | frame | combined
  deriving DecidableEq

def fields (ch : Channel) (packet : Packet) : List String :=
  match packet.2 with
  | none => []
  | some (log,args) =>
    match ch with
    | .publication => log
    | .frame => args
    | .combined => log ++ args

def chunks (ch : Channel) (ps : List Packet) : List (Bool × Bytes) :=
  (ps.flatMap (fields ch)).map fun field => (true,utf8 field)

def stream (ch : Channel) (ps : List Packet) := ((chunks ch ps).map Prod.snd).flatten

variable {n : Nat} {α β : Type} {p : Population} {s : State n} {xs : List (Step p n)}
  {names : Names n} {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String}
  {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)}
  {files : List Loaded} {table : Table} {bundle : List AssetAccess.Entry}
  {calls : List (Event α String)} {other : List (Event β String)}
  {env alt : SourceBatch.Inputs n} {rows more : List (Row n)}

def projected (names : Names n) (ops : List (Op n)) (extras : List (List String)) :=
  (List.zipWith (render names) ops extras).map expand

theorem exact (ok : CodeC10Coverage.Verified files bundle table)
    (l : Admitted files calls) (r : Admitted files other)
    (a : Aligned env rows calls) (b : Aligned alt more other)
    (same : reader env.resolve = reader alt.resolve)
    (hl : Normal names env.resolve (rows.map Row.op) (calls.map service))
    (hr : Normal names alt.resolve (more.map Row.op) (other.map service)) :
    calls.map observed = other.map observed ↔
    rows.map Row.op = more.map Row.op ∧
      (calls.map service).map extra = (other.map service).map extra :=
  (CodeC10Events.exact ok l r).trans
    (CodePublicLog.exact (recorded ok l a) (recorded ok r b) same hl hr)

theorem canonical (ok : CodeC10Coverage.Verified files bundle table)
    (valid : Admitted files calls) (a : Aligned env rows calls)
    (normal : Normal names env.resolve (rows.map Row.op) (calls.map service)) :
    projected names (rows.map Row.op) ((calls.map service).map extra) = calls.map observed := by
  rw [projected,CodePublicLog.canonical (recorded ok valid a) normal,CodeC10Events.trace ok valid]

def Checked (c : Codecs) (k : Credentials) (idle : List Nat) (texts : List String)
    (names : Names n) (s : State n) (xs : List (Step p n)) (extras : List (List String)) :=
  let packets := projected names ((journal s xs).map Row.op) extras
  [Channel.publication,.frame,.combined].all fun ch =>
    scan c k (events xs) idle texts (chunks ch packets)

theorem result (ok : CodeC10Coverage.Verified files m.entries table)
    (audit : Reviewed d m ticks s xs) (valid : Admitted files calls)
    (aligned : Aligned (fromModel d m ticks) (journal s xs) calls)
    (normal : Normal names d.resolve ((journal s xs).map Row.op) (calls.map service))
    (passed : Checked c k idle texts names s xs ((calls.map service).map extra) = true) :
    reconstruct (reader d.resolve) s (calls.map service) = some (ledger s xs) ∧
    (Ledger.Backed s → Ledger.Backed (ledger s xs)) ∧
    ∀ ch, Safe p xs s (stream ch (calls.map observed)) c texts ∧
      ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ idle →
        Protected (p.secret i) (stream ch (calls.map observed)) ∧
        PrivateRecordPrivacy.TextSafe (p.secret i) (stream ch (calls.map observed)) := by
  have log := recorded ok valid aligned
  refine ⟨?_,fun start => AssetTrace.backed start (MultiSigner.invocations xs),?_⟩
  · change reconstruct (reader (fromModel d m ticks).resolve) _ _ = _
    rw [reconstruct,CodePublicLog.recoverAll log,Option.bind_some,CodePublicLog.posted]
  · intro ch
    have mem : ch ∈ [Channel.publication,.frame,.combined] := by cases ch <;> decide
    have scanned := List.all_eq_true.mp passed ch mem
    rw [canonical ok valid aligned normal] at scanned
    exact ⟨CodeLogProtection.protectedStream audit scanned,fun _ use =>
      ⟨PrivateCoverage.signer scanned use,PrivateCoverage.signer_text scanned use⟩⟩

end SoraSwap.CodeC10Privacy
