/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageWire
import SoraSwap.BridgePosted

/-! Verify one opening proof per distinct read path against one trusted
pre-call commitment. Repeated reads must return the very same record.
A missing opening and a proved absent key are different results. -/
namespace SoraSwap.BridgeStorageReads
open BridgeStorageWire (Scope Field source reads relative physical address points returned)
open BridgeStorageTrace (Window)
open StatePoint (Store Proof commitment read)
open StateJournal (Sparse opening)
open CodeC10Cells (Trust actual)
open AssetValues (Value)
open AssetInstruction (Resolution)
open StateRoot (Bytes)

abbrev Values := Nat → Option (Option Value)

def path (g : Scope) (i : Nat) := (source i).bind (address g)

def data (g : Scope) (s : Sparse) (i : Nat) : Option (Option Value) := do
  guard (i ∈ reads)
  let f ← source i
  let key ← address g f
  let raw ← s key
  StateCell.decode g.codec f.slot raw

def request (g : Scope) (s : Sparse) (w : Window) :=
  (source w.site.1).any fun f =>
    (relative g f).any fun key =>
      (s (physical g key)).any fun raw =>
        decide (points w key ∧ returned w raw)

def paths (g : Scope) := StateJournal.needed
  ((reads.filterMap (path g)).map fun k => StateJournal.Event.get k none)

def check (g : Scope) (root : StateRoot.Word) (ps : List Proof) (ws : List Window) :=
  decide (ps.map Proof.path = paths g) && StateJournal.verified root ps &&
    ws.all (request g (opening ps))

def Received (g : Scope) (db : Store) (w : Window) :=
  ∃ f key, source w.site.1 = some f ∧ relative g f = some key ∧
    StateCell.path g.codec g.address f.name (f.index g) = some (physical g key) ∧
    points w key ∧ returned w (read db (physical g key))

variable {g : Scope} {db : Store} {ps : List Proof} {ws : List Window} {i : Nat}

theorem exact (trust : Trust db ps) (ok : check g (commitment db) ps ws = true)
    (order : ws.map Window.site = reads.map (fun j => (j,0x50))) :
    ps.map Proof.path = paths g ∧ (ps.map Proof.path).Nodup ∧
    (∀ w ∈ ws, Received g db w) ∧ data g (opening ps) = data g (actual db) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,request,List.all_eq_true,
    Option.any_eq_true] at ok
  obtain ⟨⟨shape,verified⟩,all⟩ := ok
  have ext := StateJournal.opened trust.fits verified trust.safe
  refine ⟨shape,by rw [shape]; exact StateJournal.unique _,?_,?_⟩
  · intro w mem
    obtain ⟨f,src,key,atKey,raw,got,whereAt,result⟩ := all w mem
    exact ⟨f,key,src,atKey,BridgeStorageWire.scoped_path (by simp [address,atKey]),
      whereAt,by rw [ext _ _ got]; exact result⟩
  · funext j
    by_cases mem : j ∈ reads
    · have hit : (j,0x50) ∈ ws.map Window.site := by
        rw [order]
        exact List.mem_map.mpr ⟨j,mem,rfl⟩
      obtain ⟨w,member,site⟩ := List.mem_map.mp hit
      obtain ⟨f,src,key,atKey,raw,got,_⟩ := all w member
      rw [site] at src
      change source j = some f at src
      simp only [data,src,address,atKey,Option.map_some,actual,bind,Option.bind_some,
        guard,ite_eq_left mem,pure,got,ext _ _ got]
    · simp [data,guard,mem]; rfl

theorem record {v : Value} (hit : data g (actual db) i = some (some v)) :
    ∃ f key atom, source i = some f ∧ address g f = some key ∧
      read db key = some (StateRecord.pack (StateRecord.Shape.scalar f.kind).digest [atom]) ∧
      v.kind = f.kind ∧ MixedAtom.Verified g.codec.profile g.codec.network v atom := by
  simp only [data,actual,bind,Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨_,_,f,src,key,addr,raw,rfl,decoded⟩ := hit
  obtain ⟨xs,x,eq,len,slot,kind,typed⟩ := StateCell.projected decoded
  have one : xs.length = 1 := len
  have first : xs[0]? = some x := slot
  have same : xs = [x] := by
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have head : y = x := Option.some.inj first
      simp only [List.length_cons,Nat.succ.injEq,List.length_eq_zero_iff] at one
      rw [head,one]
  rw [same] at eq
  exact ⟨f,key,x,src,addr,eq,kind,typed⟩

theorem absent (hit : data g (actual db) i = some none) :
    ∃ f key, source i = some f ∧ address g f = some key ∧ read db key = none := by
  simp only [data,actual,bind,Option.bind_eq_some_iff,Option.some.injEq] at hit
  obtain ⟨_,_,f,src,key,addr,raw,rfl,decoded⟩ := hit
  refine ⟨f,key,src,addr,?_⟩
  cases yes : read db key with
  | none => rfl
  | some raw => simp [StateCell.decode,yes] at decoded

end SoraSwap.BridgeStorageReads
