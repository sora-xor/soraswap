/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestTree
import SoraSwap.CompactField
import SoraSwap.CodeC10GuestSequence
import SoraSwap.PermitFunding

/-! A tiny synthetic image for testing nested execution order. The guest
runs all four methods, including a delegated call without any writes.
The host replies and target rows are fixtures. These tests concern the
weave relation and its PC and name checks, without a deployment audit. -/
namespace SoraSwap.CodeC10NestedChecks
open CodeC10Image (File Root Certified)
open CodeC10GuestCalls (Invocation Origin place)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestTree (Edge Closed Tree Principal)
open NoritoChecksum (Bytes little)
open CompactField (pack vector)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private def outer : Root := ⟨"outer",0,17⟩
private def inner : Root := ⟨"inner",32,17⟩
private def leaf : Root := ⟨"leaf",56,1⟩
private def view : Root := ⟨"view",76,0⟩
private def roots := [outer,inner,leaf,view]

-- All methods have zero arguments and a single Unit result.
private def padding (n : Nat) : Bytes := (List.replicate n [1,0]).flatten

private def publicRow (r : Root) : Bytes :=
  pack (pack r.method.toUTF8.data.toList) ++ padding 11 ++ pack (little 8 r.address)

private def descriptor (r : Root) : Bytes :=
  pack (little 8 r.address) ++ pack (little 4 16) ++
    pack ([0x43,0x53,0x31,0] ++ little 8 0) ++
    pack ([0x43,0x53,0x31,0] ++ little 8 1 ++ [6])

private def body : Bytes :=
  padding 2 ++ pack (little 32 CodeC10Header.abi) ++ pack (little 8 0) ++ padding 4 ++
    pack (vector (roots.map publicRow)) ++ pack (vector (roots.map descriptor)) ++ padding 4

private def raw (xs : Bytes) := xs.foldr (fun b n => b.toNat + 256 * n) 0

private def header : Bytes :=
  let crc := CodeC10Header.fold body.length (raw body) NoritoChecksum.mask.toNat
  let pad := (4 - body.length % 4) % 4
  little 15 0x0101004d5649 ++ [1] ++ little 32 CodeC10Header.abi ++
    little 4 0x52544e43 ++ little 4 (40 + body.length) ++ little 23 CodeC10Header.frame ++
    little 8 body.length ++ little 8 (crc ^^^ NoritoChecksum.mask.toNat) ++ [2] ++ body ++
    little 4 0x424c544c ++ little 4 1 ++ little 4 pad ++ little 4 8 ++
    little 7 24 ++ [1] ++ little (8 + pad) 0

-- Initialize the result slot and return its address and word count.
private def method (ids : List Nat) : List CodeC10Word.Inst :=
  ids.map CodeC10Word.Inst.syscall ++
    [.store 14 12 0,.immediate 0x20 10 12 0,.immediate 0x20 11 13 0,.immediate 0x48 0 1 0]

private def words := method [0xa9,0x2c,0xa9,0x2c] ++ method [0xa9,0x2c] ++
  method [0x2c] ++ method []

private def file : File :=
  let xs := header ++ words.flatMap fun w => little 4 (CodeC10Word.encode w)
  ⟨"test",xs.length,raw xs,header.length⟩

-- The first two methods may dispatch and transfer. The third can only
-- transfer, and the last has no service instruction.
private def labels : Nat := ((List.replicate 14 17) ++ List.replicate 5 1).foldr
    (fun m n => m + 32*n) 0

private theorem certified : Certified file roots :=
  CodeC10Image.certify labels 5
    [[(0xa9,[]),(0x2c,[1])],[(0xa9,[]),(0x2c,[9])],[(0x2c,[])],[]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def image : CodeC10Policy.Loaded := ⟨file,roots,certified⟩

private def transfer : AssetAccess.Plan := .write .transfer
private def innerPlan : AssetAccess.Plan := .both (.via "test.leaf" transfer) transfer
private def outerPlan : AssetAccess.Plan :=
  .both (.via "test.inner" innerPlan) (.both transfer (.both (.via "test.view" .none) transfer))

private def invoke (r : Root) (writes : Bool) (plan : AssetAccess.Plan) (steps : Nat) :
    Invocation :=
  ⟨⟨"test." ++ r.method,writes,.assetOps,plan⟩,
    ⟨image,1000,fun _ id _ _ =>
      if id = 0x2c ∨ id = 0xa9 then some ⟨[],[]⟩ else none⟩,
    r,fun i => if i = 12 then 0x100000 else if i = 13 then 1 else 0,
    fun _ => 0,steps⟩

-- Step counts stop at the checked return instruction.
private def a := invoke outer true outerPlan 7
private def b := invoke inner true innerPlan 5
private def c := invoke leaf true transfer 4
private def d := invoke view false .none 3

private def files := [image]
private def bundle := [a.source,b.source,c.source,d.source]

private def target (pc index : Nat) (r : Root) : CodeC10TargetRows.Call :=
  ⟨⟨pc,0,"test." ++ r.method⟩,0,0,0,0,1,index,r.method,r.address⟩
private def table := [[target 0 1 inner,target 2 3 view,target 8 2 leaf]]

private def observed (j : Invocation) :=
  j.calls.map fun vs => vs.map fun v => (v.id,(place j v).pc)

private theorem runA : observed a = some [(0xa9,0),(0x2c,1),(0xa9,2),(0x2c,3)] :=
  by decide +kernel
private theorem runB : observed b = some [(0xa9,8),(0x2c,9)] := by decide +kernel
private theorem runC : observed c = some [(0x2c,14)] := by decide +kernel
private theorem runD : observed d = some [] := by decide +kernel

private def paths (ps : List Principal) :=
  ps.map fun p => (p.callers.map (·.pc),p.site.pc)

private def children : List Tree := [.node b [.node c []],.node d []]

-- Identify writes by their caller PCs and their own PC. All four
-- transfers have the same service ID and register arguments.
private def expected : List (List Nat × Nat) := [([0,8],14),([0],9),([],1),([],3)]

private theorem completed :
    ∃ ps, Closed files bundle table a children ps ∧ paths ps = expected := by
  have ha := runA
  have hb := runB
  have hc := runC
  have hd := runD
  simp only [observed,Option.map_eq_some_iff,List.map_eq_cons_iff,Prod.mk.injEq,
    List.map_eq_nil_iff] at ha hb hc hd
  obtain ⟨_,ra,v0,_,rfl,⟨id0,pc0⟩,v1,_,rfl,⟨id1,pc1⟩,v2,_,rfl,⟨id2,pc2⟩,
    v3,_,rfl,⟨id3,pc3⟩,rfl⟩ := ha
  obtain ⟨_,rb,v8,_,rfl,⟨id8,pc8⟩,v9,_,rfl,⟨id9,pc9⟩,rfl⟩ := hb
  obtain ⟨_,rc,v14,_,rfl,⟨id14,pc14⟩,rfl⟩ := hc
  obtain ⟨_,rd,rfl⟩ := hd
  have oa : Origin files bundle a := ⟨.head _,.head _,.head _,rfl⟩
  have ob : Origin files bundle b := ⟨.tail _ (.head _),.head _,.tail _ (.head _),rfl⟩
  have oc : Origin files bundle c :=
    ⟨.tail _ (.tail _ (.head _)),.head _,.tail _ (.tail _ (.head _)),rfl⟩
  have od : Origin files bundle d :=
    ⟨.tail _ (.tail _ (.tail _ (.head _))),.head _,.tail _ (.tail _ (.tail _ (.head _))),rfl⟩
  have ab : Edge files table a v0 b :=
    ⟨_,target 0 1 inner,.head _,.head _,pc0.symm,rfl⟩
  have ad : Edge files table a v2 d :=
    ⟨_,target 2 3 view,.head _,.tail _ (.head _),pc2.symm,rfl⟩
  have bc : Edge files table b v8 c :=
    ⟨_,target 8 2 leaf,.head _,.tail _ (.tail _ (.head _)),pc8.symm,rfl⟩
  refine ⟨_,⟨oa,_,ra,.call id0 ab ob rb
    (.call id8 bc oc rc (.write .transfer id14 .nil) (.write .transfer id9 .nil))
    (.write .transfer id1 (.call id2 ad od rd .nil (.write .transfer id3 .nil)))⟩,?_⟩
  simp only [paths,expected,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    CodeC10GuestTree.descend,pc0,pc8,pc14,pc9,pc1,pc3]

-- Serializing the outer transfers first would preserve the multiset
-- but change the order of the journal.
example {ps : List Principal} (ok : Closed files bundle table a children ps) :
    paths ps ≠ [([],1),([],3),([0],9),([0,8],14)] := by
  obtain ⟨_,good,order⟩ := completed
  rw [CodeC10GuestTree.unique ok good,order]
  decide

-- Omitting the child with an empty journal is still a missing call.
example {ps : List Principal} : ¬ Closed files bundle table a [.node b [.node c []]] ps := by
  rintro ⟨_,vs,ran,h⟩
  obtain ⟨_,⟨_,vs',done,k⟩,_⟩ := completed
  cases Option.some.inj (ran.symm.trans done)
  have impossible := (CodeC10GuestTree.count h).trans (CodeC10GuestTree.count k).symm
  exact (by decide : (1 : Nat) ≠ 2) impossible

-- The observer is a genuine target at PC 2, but cannot be consumed
-- at PC 0, even if the writer and its entire subtree follow it.
private theorem wrong {v : Occurrence} (pc : (place a v).pc = 0) :
    ¬ Edge files table a v d := by
  rintro ⟨cs,t,row,listed,address,name⟩
  have eq : cs = [target 0 1 inner,target 2 3 view,target 8 2 leaf] :=
    (Prod.mk.inj (List.mem_singleton.mp row)).2
  rw [eq] at listed
  rw [pc] at address
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl
  · exact absurd name (by decide)
  · exact absurd address (by decide)
  · exact absurd address (by decide)

example {ps : List Principal} :
    ¬ Closed files bundle table a [.node d [],.node b [.node c []]] ps := by
  rintro ⟨_,vs,ran,weave⟩
  have hat := runA
  rw [observed,ran,Option.map_some,Option.some.injEq,List.map_eq_cons_iff] at hat
  obtain ⟨v,_,rfl,eq,_⟩ := hat
  obtain ⟨id,pc⟩ := Prod.mk.inj eq
  cases weave with
  | call _ edge _ _ _ _ => exact wrong pc edge
  | write op key _ => exact CodeC10GuestTree.distinct op (key.symm.trans id)

-- The fixture's return instruction writes R14 into the result table.
-- All the nested calls above use zero. Two separate calls of the short
-- method now return selected words to a single disclosure scanner.
open CodeC10GuestSequence (Part check)
open PermitFunding (people)

private def word (x : CodeC10BytePC.Word) : Invocation :=
  {d with regs := fun i => if i = 14 then x else d.regs i}

private def screen (xs : List Part) :=
  check (p := people) ⟨id,id,id⟩ ⟨none,none,["ab"]⟩ [] [] ["ab"] xs

-- The watched literal straddles the last and first bytes of two returns.
private def left := word 0x6100000000000000
private def right := word 98

example : screen [.guest left,.guest right] = none := by decide +kernel

example : screen [.guest left,.read true [33],.guest right] =
    some [0,0,0,0,0,0,0,97,33,98,0,0,0,0,0,0,0] := by decide +kernel

example : screen [.guest left,.read true (ClientEcho.utf8 "\\u006"),.guest (word 50)] =
    none := by decide +kernel

example : screen [.guest left,.read false [],.guest (word 99)] = none ∧
    screen [.guest left,.guest {right with steps := 2}] = none ∧
    check (p := people) ⟨id,id,id⟩ ⟨none,none,[]⟩ [] [0] [] [.guest left] = none := by
  decide +kernel

-- A published signing test vector split across two guest returns and two
-- readbacks. Rejection holds for any local credential selection and codecs.
private def fixture : Bytes := (people.secret 0).val
private def chunk (start : Nat) :=
  word (BitVec.ofNat 64 (raw ((fixture.drop start).take 8)))
private def pieces : List Part :=
  [.guest (chunk 0),.read true ((fixture.drop 8).take 8),
    .guest (chunk 16),.read true (fixture.drop 24)]

private theorem assembled : CodeC10GuestSequence.bytes pieces = fixture := by
  decide +kernel

example (c : ResponseTokens.Codecs) (k : ClientEcho.Credentials) :
    check (p := people) c k [] [0] [] pieces = none := by
  cases h : check (p := people) c k [] [0] [] pieces with
  | none => rfl
  | some bs =>
    have exactBytes := (CodeC10GuestSequence.accepted.mp h).2.2.2.2.trans assembled
    have protectedKey := (CodeC10GuestSequence.secrets h (List.prefix_refl bs)
      (i := 0) (.inr (by simp))).1
    rw [exactBytes] at protectedKey
    exact False.elim (protectedKey.1.1 (List.infix_refl fixture))

-- The same signer can be covered on a harmless eight-byte result.
example : check (p := people) ⟨id,id,id⟩
    ⟨some (PrivateRecord.text (people.secret 0)),none,[]⟩ [] [0] [] [.guest d] =
    some [0,0,0,0,0,0,0,0] := by decide +kernel

end SoraSwap.CodeC10NestedChecks
