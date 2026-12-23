/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentAdmission

/-! Public signatures reached by contract-to-contract dispatch. Numeric
leaves are pointers. Only the pool quote takes a final inline Boolean.
Check both directories and the parent's literal counts at each site. -/
namespace SoraSwap.CodeC10ChildSchema
open CodeC10ArgumentCatalog (directoryRows matchesBytes field byPC)
open CodeC10Header (Header entry)
open CodeC10Schema (forest Node)
open CodeC10Directory (lookup row)
open CodeC10Image (Root File)
open CodeC10Policy (Loaded)
open CodeC10Chain (qualified Location)
open CodeC10TargetRows (Call)
open CodeC10Dispatch (Table rows)
open CodeC10Literals (scalar)
open NumericScalar (Kind)
open CompactField (pack vector)
open NoritoChecksum (Bytes)

structure Spec where
  pointers : List (String × Kind)
  flag : Option String
  deriving DecidableEq, Repr

def Spec.fields (s : Spec) :=
  (s.pointers.map fun pair => (pair.1,EntrySchema.code pair.2.abi)) ++
    (s.flag.toList.map fun key => (key,3))

def Spec.schema (s : Spec) : Bytes :=
  if s.fields.isEmpty then [0] else
    1 :: pack (pack (vector (s.fields.map fun f => EntrySchema.leaf f.1 f.2)))

def Spec.nodes (s : Spec) := s.fields.map fun pair => Node.leaf pair.2
def Spec.width (s : Spec) := s.pointers.length + s.flag.toList.length

def empty : Spec := ⟨[],none⟩
def trade : Spec := ⟨[("amount_in",.quantity),("min_out",.quantity)],none⟩
def quoteInput : Spec :=
  ⟨[("amount_in",.quantity),("input_is_base",.integer),("min_out",.quantity)],none⟩
def poolQuote : Spec := {quoteInput with flag := some "require_full_fill"}

def plan : String → Option Spec
  | "dlmm.dlmm_pool.execution_account" | "dlmm.dlmm_router.execution_account"
  | "dlmm.dlmm_router.router_config" | "launchpad.liquidity_executor.execution_account"
  | "launchpad.liquidity_executor.executor_config" => some empty
  | "dlmm.dlmm_pool.swap_exact_in_base" | "dlmm.dlmm_pool.swap_exact_in_quote"
  | "dlmm.dlmm_router.route_exact_in_base" | "dlmm.dlmm_router.route_exact_in_quote"
  | "dlmm.dlmm_pool.seed_launchpad_liquidity" | "launchpad.liquidity_executor.seed_liquidity" =>
      some trade
  | "dlmm.dlmm_router.quote_direct" => some quoteInput
  | "dlmm.dlmm_pool.quote_exact_in" => some poolQuote
  | _ => none

def publicPC (r : Root) (v : Header) :=
  (entry v).any fun pair => pair.2 == r.address

def named (r : Root) (s : Spec) (v : Header) :=
  entry v == some (r.method,r.address) &&
    (field v 3).any fun a => matchesBytes a s.schema

def typed (r : Root) (s : Spec) (v : Header) :=
  (row v).any (fun desc => desc.root*4 == r.address && desc.args == s.width) &&
    ((field v 2).bind forest == some s.nodes)

def matchesRoot (f : File) (c : Call) (y : Loaded) (r : Root) (s : Spec) :=
  s.width ≤ 4 && qualified (y,r) == c.site.name && c.method == r.method && c.address == r.address &&
  (directoryRows y.file 8).any (fun vs => (vs.find? (publicPC r)).any (named r s)) &&
  (directoryRows y.file 9).any (fun vs => (vs.find? (byPC r)).any (typed r s)) &&
  (lookup y.file (r.address/4)).any fun desc =>
    desc.args == s.width && 0 < desc.results && desc.results ≤ 8192 &&
    desc.bytes ≤ 65536 && desc.bytes % 16 == 0 &&
    scalar f c.inputs == some s.width && scalar f c.outputs == some desc.results

def interval (files : List Loaded) (table : Table) (first count : Nat) :=
  ((((rows files).zip table).drop first).take count).all fun pair =>
    pair.2.all fun c => (plan c.site.name).any fun s =>
      files.any fun y => (y.directory[c.ordinal]?).any fun r => matchesRoot pair.1.1 c y r s

structure Matches (f : File) (c : Call) (y : Loaded) (r : Root) (s : Spec) : Prop where
  short : s.width ≤ 4
  name : qualified (y,r) = c.site.name
  method : c.method = r.method
  address : c.address = r.address
  publicRow : ∃ vs v a, directoryRows y.file 8 = some vs ∧ vs.find? (publicPC r) = some v ∧
    entry v = some (r.method,r.address) ∧ field v 3 = some a ∧
    a.size = s.schema.length ∧ a.raw = NoritoChecksum.read s.schema
  callable : ∃ vs v desc, directoryRows y.file 9 = some vs ∧ vs.find? (byPC r) = some v ∧
    row v = some desc ∧ desc.root*4 = r.address ∧ desc.args = s.width ∧
    (field v 2).bind forest = some s.nodes
  descriptor : ∃ desc, lookup y.file (r.address/4) = some desc ∧
    desc.args = s.width ∧ 0 < desc.results ∧ desc.results ≤ 8192 ∧
    desc.bytes ≤ 65536 ∧ desc.bytes % 16 = 0 ∧
    scalar f c.inputs = some s.width ∧ scalar f c.outputs = some desc.results

theorem matched {f c y r s} (ok : matchesRoot f c y r s) : Matches f c y r s := by
  simp only [matchesRoot,named,typed,matchesBytes,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨short,name⟩,method⟩,addr⟩,vs,get,v,find,id,a,h,size,bytes⟩,ws,read,w,pos,
    ⟨desc,parsed,pc,width⟩,types⟩,d,look,⟨⟨⟨⟨⟨len,lo⟩,hi⟩,sz⟩,align⟩,inputs⟩,outputs⟩ := ok
  exact ⟨short,name,method,addr,⟨vs,v,a,get,find,id,h,size,bytes⟩,
    ⟨ws,w,desc,read,pos,parsed,pc,width,types⟩,d,look,len,lo,hi,sz,align,inputs,outputs⟩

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

end SoraSwap.CodeC10ChildSchema
