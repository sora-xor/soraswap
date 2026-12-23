/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Privacy

/-!
A capture supplies only the ordered machine events and the host
interpretation at each approved writer and ordinal. Derive the signed
ticket, source witnesses, opcode, quantities and frame correspondence
from review of the posted history. Skipped and duplicated events are
excluded by the length and positional obligations.
-/
namespace SoraSwap.CodeC10Capture
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Admitted service observed)
open CodeC10Recording (Aligned Position Reads)
open CodePublicFrame (Names extra reader)
open MultiSigner (Step Row journal ledger)
open SourceAudit (Reviewed fromModel)
open SourceBatch (Tick)
open AssetIntent (Ticket)
open Ledger (State)
open SignerTimeline (Population)

variable {n : Nat} {α : Type} {p : Population} {s : State n} {xs : List (Step p n)}
  {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)}
  {files : List Loaded} {table : Table} {calls : List (Event α String)}
  {before after : List (Row n)} {row : Row n} {e : Event α String}

def At (d : PostedHistory.Policy n) (m : WriterAmounts.Model n)
    (ticks : Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) (e : Event α String) :=
  ∀ l call r left right u v final a req,
    WriterReceipt.Receipt d s xs before row after l call r left right u v final a req →
    ∀ site b, (m.word a.ticket)[left.length]? = some site →
      AssetBinding.bind AssetBindings.all site = some b →
      e.card.name = AssetOperands.writer a.ticket.signature.root b.calls ∧
      e.card.ordinal = site.ordinal ∧
      ∃ source, Reads e.image.file e.card e.machine source ∧
        ∃ f : SourceScope.Defaults n, ∀ pair ∈ b.write.args, ∀ value,
          CodeJournal.read (CodeScoped.isolate (fromModel d m ticks) a.ticket f)
            a.ticket left.length b pair.1 = some value → value.means d.resolve (source pair.2)

structure Capture (d : PostedHistory.Policy n) (m : WriterAmounts.Model n)
    (ticks : Ticket → Option (Tick n)) (s : State n) (xs : List (Step p n))
    (calls : List (Event α String)) : Prop where
  count : calls.length = (journal s xs).length
  host : ∀ before row after e, journal s xs = before ++ row :: after →
    calls[before.length]? = some e → At d m ticks s xs before row after e

theorem position (ok : CodeC10Coverage.Verified files m.entries table)
    (functions : m.functions = AssetBindings.all) (audit : Reviewed d m ticks s xs)
    (valid : CodeC10Events.Valid files e) (split : journal s xs = before ++ row :: after)
    (host : At d m ticks s xs before row after e) :
    Position (fromModel d m ticks) row e := by
  obtain ⟨l,call,r,left,right,u,v,final,a,req,receipt,early,site,late,b,cut,index,_,bound,
      _,_,card,mem,_,_,_,w⟩ := CodeC10Receipt.locate ok functions audit split
  have hit : (m.word a.ticket)[left.length]? = some site := by simp [cut,← index]
  have live := List.getElem?_eq_some_iff.mp hit
  obtain ⟨name,ordinal,interpretation⟩ :=
    host l call r left right u v final a req receipt site b hit bound
  have eq : e.card = card := CodeC10Catalog.key (CodeC10Entry.member.mp valid.record).1 mem
    (Prod.ext (name.trans w.function.symm) (ordinal.trans w.ordinal.symm))
  refine ⟨a.ticket,req,left.length,site,b,receipt.identified,receipt.request,receipt.name,
    live.choose,hit,bound,?_,interpretation⟩
  rw [eq]
  exact w

theorem alignment (ok : CodeC10Coverage.Verified files m.entries table)
    (functions : m.functions = AssetBindings.all) (audit : Reviewed d m ticks s xs)
    (valid : Admitted files calls) (capture : Capture d m ticks s xs calls) :
    Aligned (fromModel d m ticks) (journal s xs) calls := by
  suffices aux : ∀ (prev rest : List (Row n)) (past tail : List (Event α String)),
      journal s xs = prev ++ rest → calls = past ++ tail → prev.length = past.length →
      Aligned (fromModel d m ticks) rest tail from aux [] _ [] _ rfl rfl rfl
  intro prev rest
  induction rest generalizing prev with
  | nil =>
    intro past tail js cs len
    have count := capture.count
    simp [cs,js,len] at count
    subst tail
    exact .nil
  | cons row after ih =>
    intro past tail js cs len
    cases tail with
    | nil =>
      have count := capture.count
      simp [cs,js,len] at count
    | cons e tail =>
      have mem : e ∈ calls := by rw [cs]; simp
      have host := capture.host prev row after e js (by simp [cs,len])
      refine .cons (position ok functions audit (valid e mem) js host) ?_
      exact ih (prev ++ [row]) (past ++ [e]) tail (by simp [js]) (by simp [cs]) (by simp [len])

/-- Specialize this proposition to the generated files, source entries
    and reviewed function table. The quantified histories are external. -/
def Protects (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α : Type} {p : Population} {s : State n} {xs : List (Step p n)}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)}
    {calls : List (Event α String)} {names : Names n}
    {c : ResponseTokens.Codecs} {k : ClientEcho.Credentials} {idle : List Nat} {texts : List String},
    m.entries = bundle → m.functions = AssetBindings.all → Reviewed d m ticks s xs →
    Admitted files calls → Capture d m ticks s xs calls →
    CodePublicLog.Normal names d.resolve ((journal s xs).map Row.op) (calls.map service) →
    CodeC10Privacy.Checked c k idle texts names s xs ((calls.map service).map extra) = true →
    CodePublicLog.reconstruct (reader d.resolve) s (calls.map service) = some (ledger s xs) ∧
    (Ledger.Backed s → Ledger.Backed (ledger s xs)) ∧
    ∀ ch, CodeLogProtection.Safe p xs s (CodeC10Privacy.stream ch (calls.map observed)) c texts ∧
      ∀ i, CredentialBinding.Uses (MultiSigner.events xs) i ∨ i ∈ idle →
        PrivateCoverage.Protected (p.secret i) (CodeC10Privacy.stream ch (calls.map observed)) ∧
        PrivateRecordPrivacy.TextSafe (p.secret i) (CodeC10Privacy.stream ch (calls.map observed))

theorem protects {bundle : List AssetAccess.Entry}
    (ok : CodeC10Coverage.Verified files bundle table) : Protects files bundle := by
  intro n α p s xs d m ticks calls names c k idle texts entries functions audit valid capture normal passed
  subst bundle
  exact CodeC10Privacy.result ok audit valid (alignment ok functions audit valid capture) normal passed

end SoraSwap.CodeC10Capture
