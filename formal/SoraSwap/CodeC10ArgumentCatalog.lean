/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentPayment

/-! Cross-check both embedded descriptors against the generated writer
signature. The public descriptor carries the optional named V1 schema.
The callable at its byte PC carries a flat CS1 forest of leaf types. -/
namespace SoraSwap.CodeC10ArgumentCatalog
open AssetABI (Signature Param)
open AssetSignatures (all)
open CodeC10Image (File Root)
open CodeC10Policy (Loaded)
open CodeC10Header (Header next skip part entry)
open CodeC10Chain (qualified)
open CodeC10Directory (lookup row)
open CodeC10Schema (forest Node)
open CompactField (pack vector)
open NoritoChecksum (Bytes)

def schema (ps : List Param) : Bytes :=
  if ps.isEmpty then [0] else
    1 :: pack (pack (vector (ps.map EntrySchema.entry)))

def matchesBytes (h : Header) (bs : Bytes) :=
  h.size == bs.length && h.raw == NoritoChecksum.read bs

def openRows : Nat → Header → Option (List Header)
  | 0,h => if h.size = 0 then some [] else none
  | n+1,h => do
    let (v,t) ← next h
    return v :: (← openRows n t)

def directoryRows (f : File) (index : Nat) : Option (List Header) := do
  let h ← CodeC10Literals.metadata f index
  let n := part h.raw 0 8
  guard (8 ≤ h.size ∧ n ≤ h.size - 8)
  openRows n (CodeC10Schema.drop h 8)

def field (h : Header) (i : Nat) := do
  let (v,_) ← next (← skip i h)
  return v

def nodes (ps : List Param) := ps.map (fun p => Node.leaf (EntrySchema.code p.kind))

def named (r : Root) (ps : List Param) (v : Header) :=
  entry v == some (r.method,r.address) &&
  (field v 3).any (fun a => matchesBytes a (schema ps))

def typed (r : Root) (ps : List Param) (v : Header) :=
  (row v).any (fun shape => shape.root*4 == r.address && shape.args == ps.length) &&
    ((field v 2).bind forest == some (nodes ps))

def byName (r : Root) (v : Header) :=
  (entry v).any fun p => p.1 == r.method

def byPC (r : Root) (v : Header) :=
  (row v).any fun s => s.root == r.address / 4

def linked (x : Loaded) (r : Root) (sig : Signature) :=
  qualified (x,r) == sig.root &&
  (directoryRows x.file 8).any (fun vs => (vs.find? (byName r)).any (named r sig.params)) &&
  (directoryRows x.file 9).any (fun vs => (vs.find? (byPC r)).any (typed r sig.params)) &&
  (lookup x.file (r.address/4)).any fun shape =>
    shape.args == sig.params.length && 0 < shape.results && shape.results ≤ 8192 &&
      shape.bytes ≤ 65536 && shape.bytes % 16 == 0

def check (files : List Loaded) :=
  all.all fun sig => files.any fun x => x.directory.any fun r => linked x r sig

structure Matches (x : Loaded) (r : Root) (sig : Signature) : Prop where
  name : qualified (x,r) = sig.root
  publicRow : ∃ vs v a, directoryRows x.file 8 = some vs ∧ v ∈ vs ∧
    vs.find? (byName r) = some v ∧ entry v = some (r.method,r.address) ∧ field v 3 = some a ∧
    a.size = (schema sig.params).length ∧ a.raw = NoritoChecksum.read (schema sig.params)
  callable : ∃ vs v shape, directoryRows x.file 9 = some vs ∧ v ∈ vs ∧
    vs.find? (byPC r) = some v ∧ row v = some shape ∧ shape.root*4 = r.address ∧ shape.args = sig.params.length ∧
    (field v 2).bind forest = some (nodes sig.params)
  descriptor : ∃ shape, lookup x.file (r.address/4) = some shape ∧
    shape.args = sig.params.length ∧ 0 < shape.results ∧ shape.results ≤ 8192 ∧
    shape.bytes ≤ 65536 ∧ shape.bytes % 16 = 0

def Verified (files : List Loaded) :=
  ∀ sig ∈ all, ∃ x ∈ files, ∃ r ∈ x.directory, Matches x r sig

theorem exact {x : Loaded} {r : Root} {sig : Signature}
    (ok : linked x r sig) : Matches x r sig := by
  simp only [linked,named,typed,matchesBytes,Option.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨name,vs,h,v,mem,id,a,found,size,bytes⟩,cs,got,c,pos,
    ⟨shape,read,pc,width⟩,types⟩,s,look,⟨⟨⟨len,lo⟩,hi⟩,sz⟩,align⟩ := ok
  exact ⟨name,⟨vs,v,a,h,List.mem_of_find?_eq_some mem,mem,id,found,size,bytes⟩,
    ⟨cs,c,shape,got,List.mem_of_find?_eq_some pos,pos,read,pc,width,types⟩,
    s,look,len,lo,hi,sz,align⟩

theorem verified {files : List Loaded} (ok : check files) : Verified files := by
  intro sig mem
  obtain ⟨x,here,r,root,hit⟩ : ∃ x ∈ files, ∃ r ∈ x.directory, linked x r sig := by
    simpa only [List.any_eq_true] using List.all_eq_true.mp ok sig mem
  exact ⟨x,here,r,root,exact hit⟩

theorem matching {files bundle table a x r sig}
    (verified : Verified files) (chain : CodeC10Chain.Verified files bundle table)
    (loc : CodeC10Chain.Location files a x r)
    (mem : sig ∈ all) (same : sig.root = a.name) : Matches x r sig := by
  obtain ⟨y,h,t,k,ok⟩ := verified _ mem
  have other : CodeC10Chain.Location files a y t :=
    ⟨h,k,(ok.name.trans same).symm⟩
  obtain ⟨rfl,rfl⟩ := CodeC10Chain.identify chain loc other
  exact ok

theorem allowed {files bundle table j children ps}
    {n : Nat} {p : IdSyntax.Profile} {chain : UInt16} {e : CodeC10ArgumentBrowser.Seed}
    {r : CodeC10Exposure.Run n CodeC10HostFrame.Word} {call : MultiSigner.Call n}
    {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted}
    {delivery : BrowserSubmission.Delivery (r.p.context a.ticket.key)}
    (verified : Verified files) (linked : CodeC10Chain.Verified files bundle table)
    (tree : CodeC10GuestTree.Closed files bundle table j children ps)
    (payment : CodeC10ArgumentPayment.Paid p chain e j r call a req delivery)
    (ok : PostedHistory.Approved r.d (PostedHistory.batch call) a) :
    Matches j.image j.root a.ticket.signature := by
  obtain ⟨_,_,_,id,issued⟩ := ok
  exact matching verified linked tree.1.location issued.valid.declared (id.trans payment.method.symm)

-- Keep kernel reductions on disjoint intervals of the signature list.
def interval (files : List Loaded) (first count : Nat) :=
  ((all.drop first).take count).all fun sig =>
    files.any fun x => x.directory.any fun r => linked x r sig

def From (files : List Loaded) (first : Nat) :=
  ∀ sig ∈ all.drop first, ∃ x ∈ files, ∃ r ∈ x.directory, Matches x r sig

theorem nextInterval {files : List Loaded} {first count : Nat}
    (ok : interval files first count) (rest : From files (first+count)) : From files first := by
  intro sig hit
  have partition := List.take_append_drop count (all.drop first)
  rw [← partition,List.mem_append,List.drop_drop] at hit
  cases hit with
  | inr later => exact rest sig later
  | inl inside =>
    obtain ⟨x,here,r,root,matchRow⟩ : ∃ x ∈ files, ∃ r ∈ x.directory, linked x r sig := by
      simpa only [List.any_eq_true] using List.all_eq_true.mp ok sig inside
    exact ⟨x,here,r,root,exact matchRow⟩

theorem done {files : List Loaded} {first : Nat} (endOfList : all.drop first = []) :
    From files first := by simp [From,endOfList]

end SoraSwap.CodeC10ArgumentCatalog
