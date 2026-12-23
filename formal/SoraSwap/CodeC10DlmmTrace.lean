/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmChild
import SoraSwap.CodeC10PrincipalTree

/-!
Recover the complete transfer order from the actual guest service history.
A routed payment has a single dispatch between the router's two writes.
Use the same child index, caller and callee as argument and result delivery.
-/
namespace SoraSwap.CodeC10DlmmTrace
open CodeC10GuestCalls (Invocation place Origin)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestTree (Tree Principal Weave Closed descend Reached)
open CodeC10PrincipalTree (Visit Live collect walk)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10DlmmChild (Dispatch)
open AssetAccess (Entry)
open CodePolicy (number)

def children (k : Invocation) : Option Dispatch → List Tree
  | none => []
  | some _ => [.node k []]

def transfers (j : Invocation) (xs : List Occurrence) : Option (List Visit) := do
  let [a,b] := xs | none
  guard (a.id = 0x2c ∧ b.id = 0x2c)
  return [⟨j,a⟩,⟨j,b⟩]

def splice (j k : Invocation) (index : Nat) (xs ys : List Occurrence) :
    Option (List Visit) := do
  let [a,v,b] := xs | none
  guard (index = 1 ∧ a.id = 0x2c ∧ v.id = 0xa9 ∧ b.id = 0x2c)
  let us ← transfers k ys
  return ⟨j,a⟩ :: us ++ [⟨j,b⟩]

def schedule (j k : Invocation) (via : Option Dispatch) : Option (List Visit) := do
  let xs ← j.calls
  match via with
  | none => transfers j xs
  | some h => splice j k h.index xs (← k.calls)

variable {j k : Invocation} {xs ys : List Occurrence} {us : List Visit} {i : Nat}
    {via : Option Dispatch}
    {files : List Loaded} {bundle : List Entry} {table : Table}

theorem direct : transfers j xs = some us ↔
    ∃ a b, xs = [a,b] ∧ a.id = 0x2c ∧ b.id = 0x2c ∧ us = [⟨j,a⟩,⟨j,b⟩] := by
  constructor
  · intro ok
    unfold transfers at ok
    split at ok <;> try contradiction
    rename_i a b
    simp [guard,Option.bind_eq_some_iff] at ok
    exact ⟨a,b,rfl,ok.1.1,ok.1.2,ok.2.symm⟩
  · rintro ⟨a,b,rfl,left,right,rfl⟩
    simp [transfers,guard,left,right]

theorem routed : splice j k i xs ys = some us ↔
    ∃ a v b x y, i = 1 ∧ xs = [a,v,b] ∧ ys = [x,y] ∧
      a.id = 0x2c ∧ v.id = 0xa9 ∧ b.id = 0x2c ∧ x.id = 0x2c ∧ y.id = 0x2c ∧
      us = [⟨j,a⟩,⟨k,x⟩,⟨k,y⟩,⟨j,b⟩] := by
  constructor
  · intro ok
    unfold splice at ok
    split at ok <;> try contradiction
    rename_i a v b
    simp only [bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨_,hits,visits,pair,rfl⟩ := ok
    simp [guard] at hits
    obtain ⟨x,y,child,left,right,rfl⟩ := direct.mp pair
    exact ⟨a,v,b,x,y,hits.1,rfl,child,hits.2.1,hits.2.2.1,hits.2.2.2,left,right,rfl⟩
  · rintro ⟨a,v,b,x,y,rfl,rfl,rfl,first,call,last,left,right,rfl⟩
    simp [splice,transfers,guard,first,call,last,left,right]

def localWrite (j : Invocation) (v : Occurrence) : Principal := ⟨[],place j v⟩

structure Ordered (files : List Loaded) (bundle : List Entry) (table : Table)
    (j k : Invocation) (via : Option Dispatch) (us : List Visit) : Prop where
  count : us.length = if via.isSome then 4 else 2
  transfer : ∀ a ∈ us, a.event.id = 0x2c
  tree : ∃ ps, Closed files bundle table j (children k via) ps ∧
    us.map Visit.site = ps.map Principal.site
  walk : collect 4 j (children k via) = some us
  live : ∀ a ∈ us, Live a

structure Endpoints (files : List Loaded) (bundle : List Entry) (table : Table)
    (j k : Invocation) (via : Option Dispatch) : Prop where
  parent : Origin files bundle j
  child : Origin files bundle k
  target : ∀ h, via = some h → ∃ vs v, j.calls = some vs ∧ vs[h.index]? = some v ∧
    CodeC10GuestTree.Edge files table j v k

theorem ordered (link : Endpoints files bundle table j k via)
    (ok : schedule j k via = some us) : Ordered files bundle table j k via us := by
  obtain ⟨origin,child,linked⟩ := link
  obtain ⟨vs,ran,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases via with
  | none =>
    obtain ⟨a,b,rfl,left,right,rfl⟩ := direct.mp rest
    refine ⟨rfl,?_,⟨[localWrite j a,localWrite j b],
      ⟨origin,_,ran,.write .transfer left (.write .transfer right .nil)⟩,rfl⟩,?_,?_⟩
    · simp [left,right]
    · simp [collect,children,ran,walk,left,right]
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro visit (rfl|rfl)
      · exact CodeC10PrincipalTree.localLive ran a (by simp)
      · exact CodeC10PrincipalTree.localLive ran b (by simp)
  | some h =>
    obtain ⟨ws,sub,spliced⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨a,v,b,x,y,index,rfl,rfl,first,call,last,left,right,rfl⟩ := routed.mp spliced
    obtain ⟨seen,site,events,atSite,sent⟩ := linked h rfl
    rw [ran] at events
    cases Option.some.inj events
    rw [index] at atSite
    cases Option.some.inj (show some v = some site from atSite)
    refine ⟨rfl,?_,⟨[localWrite j a,descend (place j v) (localWrite k x),
      descend (place j v) (localWrite k y),localWrite j b],
      ⟨origin,_,ran,.write .transfer first (.call call sent child sub
        (.write .transfer left (.write .transfer right .nil))
        (.write .transfer last .nil))⟩,rfl⟩,?_,?_⟩
    · simp [first,last,left,right]
    · simp [collect,children,ran,sub,walk,first,call,last,left,right]
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro visit (rfl|rfl|rfl|rfl)
      · exact CodeC10PrincipalTree.localLive ran a (by simp)
      · exact CodeC10PrincipalTree.localLive sub x (by simp)
      · exact CodeC10PrincipalTree.localLive sub y (by simp)
      · exact CodeC10PrincipalTree.localLive ran b (by simp)

/-- A different ordinal, omitted transfer, extra dispatch or unexpected
    principal service cannot yield the required payment trace. -/
theorem position {h : Dispatch} (ok : schedule j k (some h) = some us) :
    h.index = 1 ∧ ∃ a v b x y, j.calls = some [a,v,b] ∧ k.calls = some [x,y] ∧
      a.cut < v.cut ∧ v.cut < b.cut ∧ x.cut < y.cut ∧
      us = [⟨j,a⟩,⟨k,x⟩,⟨k,y⟩,⟨j,b⟩] := by
  simp only [schedule,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,ran,ys,sub,spliced⟩ := ok
  obtain ⟨a,v,b,x,y,atOne,rfl,rfl,_,_,_,_,_,rfl⟩ := routed.mp spliced
  have before := CodeC10GuestCalls.ordered ran
  have within := CodeC10GuestCalls.ordered sub
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at before within
  exact ⟨atOne,a,v,b,x,y,ran,sub,before.1.1,before.2.1,within.1,rfl⟩

def Permitted (files : List Loaded) (bundle : List Entry) (table : Table)
    (j : Invocation) (us : List Visit) :=
  ∀ a ∈ us, CodeTrace.Permission bundle j.source .transfer ∧
    ∃ card, CodeC10ByteAssets.Write files table a.site.image a.site.root
      a.event.trail .transfer card

theorem permitted (audit : CodeC10ByteAudit.Checked files bundle table)
    (run : Ordered files bundle table j k via us) : Permitted files bundle table j us := by
  obtain ⟨ps,closed,eq⟩ := run.tree
  intro a mem
  have point : a.site ∈ ps.map Principal.site := eq ▸ List.mem_map_of_mem mem
  obtain ⟨p,h,same⟩ := List.mem_map.mp point
  obtain ⟨op,card,num,allow,write⟩ := CodeC10GuestTree.authorized audit closed h
  rw [same] at num write
  have code : number op = 0x2c := num.symm.trans (run.transfer a mem)
  have move : op = .transfer := by cases op <;> first | rfl | contradiction
  subst op
  exact ⟨allow,card,write⟩

open CodeC10GuestIsolation (Same outputs)
open CodeC10PrincipalTree (Pair)
open CodeC10GuestQueue (Aligned)

theorem mirrored {j' k' : Invocation} (left : Same j j') (right : Same k k')
    (ok : schedule j k via = some us) :
    ∃ vs, schedule j' k' via = some vs ∧ Aligned Pair us vs := by
  obtain ⟨xs,ran,rest⟩ := Option.bind_eq_some_iff.mp ok
  have ran' := (outputs left).2.symm.trans ran
  cases via with
  | none =>
    obtain ⟨a,b,rfl,x,y,rfl⟩ := direct.mp rest
    refine ⟨[⟨j',a⟩,⟨j',b⟩],Option.bind_eq_some_iff.mpr ⟨_,ran',?_⟩,
      .cons ⟨left,rfl⟩ (.cons ⟨left,rfl⟩ .nil)⟩
    exact direct.mpr ⟨a,b,rfl,x,y,rfl⟩
  | some h =>
    obtain ⟨ys,sub,spliced⟩ := Option.bind_eq_some_iff.mp rest
    have sub' := (outputs right).2.symm.trans sub
    obtain ⟨a,v,b,x,y,index,rfl,rfl,first,call,last,l,r,rfl⟩ := routed.mp spliced
    refine ⟨[⟨j',a⟩,⟨k',x⟩,⟨k',y⟩,⟨j',b⟩],Option.bind_eq_some_iff.mpr
      ⟨_,ran',Option.bind_eq_some_iff.mpr ⟨_,sub',?_⟩⟩,
      .cons ⟨left,rfl⟩ (.cons ⟨right,rfl⟩ (.cons ⟨right,rfl⟩ (.cons ⟨left,rfl⟩ .nil)))⟩
    exact routed.mpr ⟨a,v,b,x,y,index,rfl,rfl,first,call,last,l,r,rfl⟩

end SoraSwap.CodeC10DlmmTrace
