/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildSchema

/-! Recover the complete result signature at each dispatch. Public
metadata carries both the printed type and the return schema. The CS1
callable record independently describes the product and leaf types. -/
namespace SoraSwap.CodeC10DeliverySchema
open CodeC10ArgumentCatalog (directoryRows matchesBytes field byPC)
open CodeC10ChildSchema (publicPC)
open CodeC10Header (Header entry)
open CodeC10Schema (forest Node)
open CodeC10Directory (lookup row)
open CodeC10Image (Root File)
open CodeC10Policy (Loaded)
open CodeC10Chain (qualified Location)
open CodeC10TargetRows (Call)
open CodeC10Dispatch (Table rows)
open CodeC10Literals (scalar)
open CompactField (pack vector)
open NoritoChecksum (little)

inductive Kind where
  | integer | quantity | account | asset | blob
  deriving DecidableEq, Repr

def Kind.code : Kind → Nat
  | .integer => 0
  | .quantity => 2
  | .account => 7
  | .asset => 8
  | .blob => 13

def Kind.label : Kind → String
  | .integer => "int"
  | .quantity => "quantity"
  | .account => "AccountId"
  | .asset => "AssetDefinitionId"
  | .blob => "bytes"

def plan : String → Option (List Kind)
  | "dlmm.dlmm_pool.execution_account" | "dlmm.dlmm_router.execution_account"
  | "launchpad.liquidity_executor.execution_account" => some [.account]
  | "dlmm.dlmm_pool.swap_exact_in_base" | "dlmm.dlmm_pool.swap_exact_in_quote"
  | "dlmm.dlmm_router.route_exact_in_base" | "dlmm.dlmm_router.route_exact_in_quote"
  | "dlmm.dlmm_pool.seed_launchpad_liquidity" | "launchpad.liquidity_executor.seed_liquidity"
  | "dlmm.dlmm_router.quote_direct" | "dlmm.dlmm_pool.quote_exact_in" => some [.quantity]
  | "dlmm.dlmm_router.router_config" => some [.asset,.asset,.integer,.account,.blob,.integer]
  | "launchpad.liquidity_executor.executor_config" =>
      some [.blob,.asset,.asset,.account,.account,.account,.account,.integer]
  | _ => none

def nodes (ks : List Kind) :=
  (if ks.length = 1 then [] else [Node.product ks.length]) ++
    ks.map fun k => Node.leaf k.code

def schema (ks : List Kind) :=
  let tuple := little 4 1 ++ pack (little 2 ks.length)
  let fields := (if ks.length = 1 then [] else [tuple]) ++ ks.map fun k => EntrySchema.node k.code
  1 :: pack (pack (vector fields))

def label (ks : List Kind) :=
  let types := String.intercalate ", " (ks.map Kind.label)
  let name := if ks.length = 1 then types else "(" ++ types ++ ")"
  1 :: pack (pack (ClientEcho.utf8 name))

def named (r : Root) (ks : List Kind) (v : Header) :=
  entry v == some (r.method,r.address) &&
    (field v 4).any (fun a => matchesBytes a (label ks)) &&
    (field v 5).any (fun a => matchesBytes a (schema ks))

def typed (r : Root) (ks : List Kind) (v : Header) :=
  (row v).any (fun d => d.root*4 == r.address && d.results == ks.length) &&
    ((field v 3).bind forest == some (nodes ks))

def matchesRoot (f : File) (c : Call) (y : Loaded) (r : Root) (ks : List Kind) :=
  0 < ks.length && ks.length ≤ 8 && qualified (y,r) == c.site.name &&
  (directoryRows y.file 8).any (fun vs => (vs.find? (publicPC r)).any (named r ks)) &&
  (directoryRows y.file 9).any (fun vs => (vs.find? (byPC r)).any (typed r ks)) &&
  (lookup y.file (r.address/4)).any fun d =>
    d.results == ks.length && scalar f c.outputs == some ks.length

structure Matches (f : File) (c : Call) (y : Loaded) (r : Root) (ks : List Kind) : Prop where
  width : 0 < ks.length ∧ ks.length ≤ 8
  name : qualified (y,r) = c.site.name
  publicRow : ∃ vs v a b, directoryRows y.file 8 = some vs ∧ vs.find? (publicPC r) = some v ∧
    entry v = some (r.method,r.address) ∧ field v 4 = some a ∧
    a.size = (label ks).length ∧ a.raw = NoritoChecksum.read (label ks) ∧
    field v 5 = some b ∧ b.size = (schema ks).length ∧ b.raw = NoritoChecksum.read (schema ks)
  callable : ∃ vs v d, directoryRows y.file 9 = some vs ∧ vs.find? (byPC r) = some v ∧
    row v = some d ∧ d.root*4 = r.address ∧ d.results = ks.length ∧
    (field v 3).bind forest = some (nodes ks)
  descriptor : ∃ d, lookup y.file (r.address/4) = some d ∧
    d.results = ks.length ∧ scalar f c.outputs = some ks.length

theorem matched {f c y r ks} (ok : matchesRoot f c y r ks) : Matches f c y r ks := by
  simp only [matchesRoot,named,typed,matchesBytes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨width,name⟩,vs,read,v,pos,⟨id,a,h,n,w⟩,b,get,i,z⟩,ws,rows,u,hit,
    ⟨d,parsed,pc,len⟩,types⟩,q,look,out,results⟩ := ok
  exact ⟨width,name,⟨vs,v,a,b,read,pos,id,h,n,w,get,i,z⟩,
    ⟨ws,u,d,rows,hit,parsed,pc,len,types⟩,q,look,out,results⟩

def interval (files : List Loaded) (table : Table) (first count : Nat) :=
  ((((rows files).zip table).drop first).take count).all fun pair =>
    pair.2.all fun c => (plan c.site.name).any fun s =>
      files.any fun y => (y.directory[c.ordinal]?).any fun r => matchesRoot pair.1.1 c y r s

def From (files : List Loaded) (table : Table) (first : Nat) :=
  ∀ pair ∈ ((rows files).zip table).drop first, ∀ c ∈ pair.2,
    ∃ s, plan c.site.name = some s ∧
      ∃ y ∈ files, ∃ r, y.directory[c.ordinal]? = some r ∧ Matches pair.1.1 c y r s

def Verified (files : List Loaded) (table : Table) :=
  files.length = table.length ∧ From files table 0

theorem nextInterval {files table first count}
    (pass : interval files table first count)
    (tail : From files table (first + count)) : From files table first := by
  intro pair hit c mem
  rw [← List.take_append_drop count (((rows files).zip table).drop first),List.mem_append,
    List.drop_drop] at hit
  rcases hit with firstHalf | rest
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp pass pair firstHalf) c mem
    simp only [Option.any_eq_true,List.any_eq_true] at ok
    obtain ⟨s,h,y,m,r,get,ok⟩ := ok
    exact ⟨s,h,y,m,r,get,matched ok⟩
  exact tail pair rest c mem

theorem done {files table first} (endOfList : ((rows files).zip table).drop first = []) :
    From files table first := by simp [From,endOfList]

theorem target {files table bundle x y r c cs a}
    (verified : Verified files table) (chain : CodeC10Chain.Verified files bundle table)
    (parent : ((x,cs) ∈ (rows files).zip table)) (member : c ∈ cs)
    (location : Location files a y r) (name : a.name = c.site.name) :
    ∃ s, plan c.site.name = some s ∧ y.directory[c.ordinal]? = some r ∧ Matches x.1 c y r s := by
  obtain ⟨s,selected,z,inFile,u,key,found⟩ :=
    verified.2 (x,cs) (by simpa using parent) c member
  have other : Location files a z u :=
    ⟨inFile,List.mem_of_getElem? key,name.trans found.name.symm⟩
  obtain ⟨rfl,rfl⟩ := CodeC10Chain.identify chain location other
  exact ⟨s,selected,key,found⟩

end SoraSwap.CodeC10DeliverySchema
