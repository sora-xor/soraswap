/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeEffect
import SoraSwap.CodeC10HostBatch

/-! Match retained principal host instructions to ordinary authorization
frames. The independent directory must check the contract instance, live
subject, runtime context and immutable entrypoint grant for the site and
return the subject's original AccountId bytes. The host model uses opaque
identifiers for these. Registration records its owner in a definition and
consumes no monetary instruction. Delegated minting is a separate permission. -/
namespace SoraSwap.PurposeHost
open StateRoot (Bytes)
open CodeC10HostQueue (Input Frame project change Pricing State)
open CodeC10HostBatch (effect effects prepared run)
open CodeC10Events (service Admitted)
open AssetEmission (Rules)
open Ledger (Op)
open PurposeFrames (Instruction valid)
open QuantityFact (monetary)
open QuantityTape (count)

abbrev Directory := CodeCatalog.Card → Frame → Nat → Option Bytes

variable {n : Nat}

def authority (directory : Directory) (i : Input n) (o : Op n) : Option Bytes :=
  match i.origin.active, i.origin.grant with
  | some frame, some grant =>
    if i.event.card ∈ CodeC10Entry.cards i.event.image ∧
        (service i.event).1 = AssetTrace.kind o.action then
      directory i.event.card frame grant
    else none
  | _,_ => none

/-- The tenth stable field is the definition owner. -/
def owner (id raw : Bytes) : Option Bytes :=
  (KeyedDefinition.read id raw).bind fun v => v.stable[9]?

def exactMatch (keys : KeyedAssets.Registry n) (o : Op n) (x : Instruction) : Bool :=
  let wallet := keys.wallet o.asset
  match o.action,x.operation with
  | .transfer i j q, .transfer .direct [l] =>
    decide (l.source = wallet i ∧ l.destination = wallet j ∧
      0 < q ∧ KeyedQuantity.quantity l.amount = some q)
  | .mint i q, .supply true w amount
  | .burn i q, .supply false w amount =>
    decide (w = wallet i ∧ 0 < q ∧ KeyedQuantity.quantity amount = some q)
  | _,_ => false

def item (directory : Directory) (r : Rules n) (i : Input n) (o : Op n)
    (next : Option Instruction) : Bool :=
  match authority directory i o with
  | none => false
  | some subject =>
    if monetary o then
      next.any fun x => decide (x.subject = subject) && valid x && exactMatch r.keys o x
    else
      decide (owner (r.keys.definition o.asset) (r.registration o.asset) = some subject)

def scan (directory : Directory) (r : Rules n) :
    List (Input n) → List (Op n) → List Instruction → Bool
  | [], [], xs => xs.isEmpty
  | i :: rest, o :: ops, xs =>
    item directory r i o xs[0]? &&
      scan directory r rest ops (if monetary o then xs.tail else xs)
  | _,_,_ => false

def check (directory : Directory) (r : Rules n) (inputs : List (Input n))
    (ops : List (Op n)) (instructions : List Instruction) : Bool :=
  scan directory r inputs ops instructions

structure Bound (directory : Directory) (i : Input n) (o : Op n) (subject : Bytes) : Prop where
  site : i.event.card ∈ CodeC10Catalog.book
  owner : i.event.card.owner = i.event.image.file.owner
  source : ∃ f ∈ AssetBindings.all, f.name = i.event.card.name ∧
    f.writes[i.event.card.ordinal]? = some i.event.card.write
  kind : (service i.event).1 = AssetTrace.kind o.action
  instruction : project (effect i o).instruction = some o
  stamp : ∃ frame grant, i.origin.active = some frame ∧ i.origin.grant = some grant ∧
    directory i.event.card frame grant = some subject ∧
    (effect i o).origin = ⟨frame.subject,some frame,some grant⟩

def At (directory : Directory) (r : Rules n) (i : Input n) (o : Op n)
    (xs : List Instruction) (j : Nat) :=
  ∃ subject, Bound directory i o subject ∧
    if monetary o then
      ∃ x, xs[j]? = some x ∧ x.subject = subject ∧ valid x = true ∧ exactMatch r.keys o x = true
    else owner (r.keys.definition o.asset) (r.registration o.asset) = some subject

variable {d : Directory} {r : Rules n} {i : Input n} {o : Op n} {subject : Bytes}
  {inputs : List (Input n)} {ops left right : List (Op n)} {xs : List Instruction}
  {x : Instruction} {j : Nat}

theorem bound (hit : authority d i o = some subject) : Bound d i o subject := by
  unfold authority at hit
  split at hit <;> try contradiction
  rename_i frame grant active approved
  split at hit <;> try contradiction
  rename_i checked
  obtain ⟨member,kind⟩ := checked
  obtain ⟨site,name⟩ := CodeC10Entry.member.mp member
  refine ⟨site,name,CodeC10Catalog.source site,kind,CodeC10HostQueue.issue _ _,
    frame,grant,active,approved,hit,?_⟩
  simp [effect,CodeC10HostQueue.stamp,active,approved]

theorem checked (ok : item d r i o xs[j]? = true) : At d r i o xs j := by
  unfold item at ok
  split at ok <;> try contradiction
  rename_i s hit
  refine ⟨s,bound hit,?_⟩
  split at ok
  · rename_i yes
    rw [ite_eq_left yes]
    cases h : xs[j]? with
    | none => simp [h] at ok
    | some x =>
      simp only [h,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨x,rfl,ok.1.1,ok.1.2,ok.2⟩
  · rename_i no
    rw [ite_eq_right no]
    exact of_decide_eq_true ok

theorem size (ok : check d r inputs ops xs = true) :
    inputs.length = ops.length ∧ xs.length = count ops := by
  unfold check at ok
  induction ops generalizing inputs xs with
  | nil =>
    cases inputs <;> simp [scan] at ok
    simp [ok,count]
  | cons o ops ih =>
    cases inputs with
    | nil => contradiction
    | cons i rest =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases flag : monetary o with
      | false =>
        rw [ite_eq_right (by simp [flag])] at tail
        simpa [count,flag] using ih tail
      | true =>
        obtain ⟨_,_,h⟩ := checked head
        rw [ite_eq_left flag] at h tail
        obtain ⟨_,first,_⟩ := h
        cases xs with
        | nil => contradiction
        | cons x xs => simpa [count,flag] using ih tail

theorem position (ok : check d r inputs (left ++ o :: right) xs = true) :
    ∃ i, inputs[left.length]? = some i ∧ At d r i o xs (count left) := by
  unfold check at ok
  induction left generalizing inputs xs with
  | nil =>
    cases inputs with
    | nil => contradiction
    | cons i rest => exact ⟨i,rfl,checked (Bool.and_eq_true_iff.mp ok).1⟩
  | cons y rest ih =>
    cases inputs with
    | nil => contradiction
    | cons i ins =>
      obtain ⟨k,index,found⟩ := ih (Bool.and_eq_true_iff.mp ok).2
      refine ⟨k,index,?_⟩
      cases flag : monetary y <;> simpa [At,count,flag] using found

theorem payment (ok : check d r inputs (left ++ o :: right) xs = true)
    (paid : monetary o = true) :
    ∃ i x, inputs[left.length]? = some i ∧ xs[count left]? = some x ∧
      Bound d i o x.subject ∧ valid x = true ∧ exactMatch r.keys o x = true := by
  obtain ⟨i,index,s,frame,hit⟩ := position ok
  rw [ite_eq_left paid] at hit
  obtain ⟨x,atX,rfl,yes,matchOp⟩ := hit
  exact ⟨i,x,index,atX,frame,yes,matchOp⟩

/-- Every accepted ordinary frame yields exactly one part, and reading it
back yields the projected event movement with the same positive quantity. -/
theorem movement {keys : KeyedAssets.Registry n} (ok : exactMatch keys o x = true) :
    ∃ p q, PurposeEffect.parts x = [p] ∧ 0 < q ∧ KeyedQuantity.quantity p.amount = some q ∧
      PurposeEffect.decode (keys.definition o.asset) p = some (EventRecovery.move keys o) := by
  unfold exactMatch at ok
  dsimp only at ok
  split at ok <;> try contradiction
  · rename_i i j q l act body
    obtain ⟨src,dst,pos,read⟩ := of_decide_eq_true ok
    refine ⟨.transfer l,q,by simp [PurposeEffect.parts,body],pos,read,?_⟩
    simp [PurposeEffect.decode,PurposeEffect.Part.amount,read,EventRecovery.move,act,src,dst]
  · rename_i i q w amount act body
    obtain ⟨wallet,pos,read⟩ := of_decide_eq_true ok
    refine ⟨.supply true w amount,q,by simp [PurposeEffect.parts,body],pos,read,?_⟩
    simp [PurposeEffect.decode,PurposeEffect.Part.amount,read,EventRecovery.move,act,wallet]
  · rename_i i q w amount act body
    obtain ⟨wallet,pos,read⟩ := of_decide_eq_true ok
    refine ⟨.supply false w amount,q,by simp [PurposeEffect.parts,body],pos,read,?_⟩
    simp [PurposeEffect.decode,PurposeEffect.Part.amount,read,EventRecovery.move,act,wallet]

theorem single (ok : check d r inputs ops xs = true) :
    ∀ x ∈ xs, (PurposeEffect.parts x).length = 1 := by
  intro x mem
  obtain ⟨j,hit⟩ := List.mem_iff_getElem?.mp mem
  have limit := (List.getElem?_eq_some_iff.mp hit).choose
  rw [(size ok).2] at limit
  obtain ⟨l,y,z,rfl,paid,idx⟩ := QuantityTape.select limit
  obtain ⟨_,w,_,atW,_,_,matchOp⟩ := payment ok paid
  rw [idx,hit] at atW
  cases Option.some.inj atW
  obtain ⟨_,_,parts,_⟩ := movement matchOp
  rw [parts,List.length_singleton]

theorem registration {a : Ledger.Asset} {b : KeyedAssets.Checkpoint}
    (ok : check d r inputs (left ++ ⟨a,.registerOnce⟩ :: right) xs = true)
    (eligible : AssetEmission.eligible r b ⟨a,.registerOnce⟩ = true) :
    let id := r.keys.definition a
    ∃ i subject raw, inputs[left.length]? = some i ∧ Bound d i ⟨a,.registerOnce⟩ subject ∧
      b.initial.assets.image id = none ∧ owner id (r.registration a) = some subject ∧
      b.final.assets.image id = some raw ∧ owner id raw = some subject := by
  obtain ⟨i,index,s,frame,owned⟩ := position ok
  obtain ⟨new,first,last,raw,event,stored,parsed,_,_,stable⟩ := AssetEmission.registered eligible
  change owner (r.keys.definition a) (r.registration a) = some s at owned
  refine ⟨i,s,raw,index,frame,new,owned,stored,?_⟩
  simp only [owner,event,Option.bind_some] at owned
  simp [owner,parsed,stable,AssetEmission.persisted,owned]

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {ρ : AssetInstruction.Resolution n}
  {query : Option CodeC10Queue.Catalog} {fees : Pricing n} {s t : State n}
  {gs : List Nat}

/-- Locate the actual retained queue item, even with an existing queue
prefix. The code, event, frame and recording hypotheses are those of the
production host batch semantics. -/
theorem retained (ok : check d r inputs (left ++ o :: right) xs = true)
    (verified : CodeC10Coverage.Verified files bundle table)
    (admitted : Admitted files (inputs.map Input.event)) (ready : prepared ρ inputs)
    (recording : CodePublicLog.Recording ρ (left ++ o :: right) ((inputs.map Input.event).map service))
    (queue : CodeC10Queue.Valid change s.queued) (ran : run query fees s inputs = some (t,gs)) :
    ∃ i, inputs[left.length]? = some i ∧ At d r i o xs (count left) ∧
      t.queued.items[s.queued.items.length + left.length]? = some (effect i o) := by
  rw [CodeC10HostBatch.same verified admitted ready recording queue] at ran
  obtain ⟨_,ordered,_⟩ := CodeC10HostBatch.ordered ran queue
  obtain ⟨i,index,seen⟩ := position ok
  refine ⟨i,index,seen,?_⟩
  rw [ordered,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,effects,
    List.getElem?_zipWith,index,List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

end SoraSwap.PurposeHost
