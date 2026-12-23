/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.GrantAccount
import SoraSwap.PurposeExecution

/-! Derive the directory from the retained effects. Check every occurrence
against its own ordered record, including the numeric subject, full active
frame, grant, executing entry and physical write site. Reusing an actor
number with different account bytes cannot pass this check. -/
namespace SoraSwap.GrantBook
open StateRoot (Bytes)
open CodeC10Events (Event)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Input Frame Stamp stamp)
open SignerTimeline (Population)
open PurposeContract (Data)
open PurposeHost (Directory Bound)
open QuantityCoverage (Authority Authentic)
open KeyedWorld (World)

structure Site where
  card : CodeCatalog.Card
  owner : String
  method : String
  address : Nat
  mask : Nat
  deriving DecidableEq

def site (e : Event Word String) : Site :=
  ⟨e.card,e.image.file.owner,e.entry.method,e.entry.address,e.entry.mask⟩

structure Claim where
  place : Site
  origin : Stamp
  account : Bytes
  deriving DecidableEq

abbrev Column := List (Option Claim)
abbrev Table := List Column

def lookup (table : Table) (actor : Nat) : Option Bytes :=
  ((table.flatten.filterMap id).find? fun v => v.origin.authority == actor).map Claim.account

def directory (table : Table) : Directory :=
  fun _ f _ => lookup table f.subject

variable {n : Nat} {pop : Population}

def bind (c : Data pop n) (table : Table) := {c with directory := directory table}

def label (table : Table) (i : Input n) : Option Claim := do
  let f ← i.origin.active
  let g ← i.origin.grant
  let bytes ← directory table i.event.card f g
  return ⟨site i.event,stamp i.origin,bytes⟩

def matchesTable (c : Data pop n) (table : Table) :=
  decide (c.hosts.map (List.map (label table)) = table)

def review (c : Data pop n) (table : Table) :=
  matchesTable c table && PurposeContract.review (bind c table)

structure Verified (c : Data pop n) (table : Table) (auth : Authority)
    (entries : List AssetAccess.Entry) (u v : World) (actual : List Bytes) : Prop where
  accepted : PurposeContract.Verified (bind c table) auth entries u v actual
  matched : c.hosts.map (List.map (label table)) = table

variable {c : Data pop n} {table : Table} {auth : Authority} {entries : List AssetAccess.Entry}
  {u v : World} {actual : List Bytes} {j k : Nat} {is : List (Input n)} {i : Input n}
  {o : Ledger.Op n} {account : Bytes}

theorem ignored (c : Data pop n) (table : Table) (external : Directory) :
    review {c with directory := external} table = review c table := by rfl

theorem checked (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual u v)
    (ok : review c table = true) : Verified c table auth entries u v actual := by
  obtain ⟨same,pass⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨PurposeContract.checked approved mapped backed native pass,of_decide_eq_true same⟩

theorem labelled (host : Bound (directory table) i o account) :
    label table i = some ⟨site i.event,stamp i.origin,account⟩ := by
  obtain ⟨_,_,active,grant,subject,_⟩ := host.stamp
  simp [label,active,grant,subject]

theorem identifies (host : Bound (directory table) i o account) :
    lookup table (stamp i.origin).authority = some account := by
  obtain ⟨frame,_,active,_,subject,_⟩ := host.stamp
  have same : (stamp i.origin).authority = frame.subject := by simp [stamp,active]
  rw [same]
  exact subject

theorem consistent {other : Input n} {op : Ledger.Op n} {bytes : Bytes}
    (first : Bound (directory table) i o account)
    (second : Bound (directory table) other op bytes)
    (same : (stamp i.origin).authority = (stamp other.origin).authority) :
    account = bytes := by
  have hit := identifies first
  rw [same,identifies second] at hit
  exact (Option.some.inj hit).symm

theorem position {col : Column} (pass : Verified c table auth entries u v actual)
    (call : c.hosts[j]? = some is) (atHost : is[k]? = some i)
    (host : Bound (directory table) i o account) (column : table[j]? = some col) :
    col[k]? = some (some ⟨site i.event,stamp i.origin,account⟩) := by
  rw [← pass.matched,List.getElem?_map,call,Option.map_some] at column
  cases Option.some.inj column
  rw [List.getElem?_map,atHost,Option.map_some,labelled host]

end SoraSwap.GrantBook
