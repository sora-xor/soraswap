/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReceiptOrder

/-! Selection of a complete block before the native D7 reader. The
verified block API and projected transaction fields are parameters.
Network positions and output proof positions are different observations. -/
namespace SoraSwap.ReceiptSelection
open KeyedReceipt (Cut Pin)
open StateRoot (Bytes)
open EmissionInput (Delivery)
open ReceiptOrder (ordered)

structure Block where
  cut : Cut
  inputs : Nat
  outputs : Nat

structure Committed where
  external : Option Delivery
  network : Option Nat
  output : Nat
  identity : Bytes

structure Verifier where
  included : Block → Committed → Bool
  witness : Committed → Bool

def verify (v : Verifier) (b : Block) (r : Committed) (d : Delivery) : Option Nat := do
  if !v.included b r then none else
  let tx ← r.external
  if v.witness r && decide (tx.signature = d.signature ∧ tx.payload = d.payload)
    then r.network else none

def full (b : Block) (rs : List Committed) (indices : List Nat) :=
  decide (rs.length < 2^64 ∧ rs.length = b.inputs ∧ b.inputs = b.outputs ∧
    indices = List.range rs.length ∧ rs.map Committed.output = List.range rs.length)

def authenticate (v : Verifier) (b : Block) (pin : Pin) (rs : List Committed)
    (ds : List Delivery) : Option (List Nat) :=
  if b.cut.global && decide (2 ≤ b.cut.pin.height ∧ b.cut.pin = pin) then
    (ordered (verify v b) rs ds).filter (full b rs)
  else none

structure Verified (v : Verifier) (b : Block) (r : Committed) (d : Delivery) (i : Nat) : Prop where
  proof : v.included b r = true
  external : r.external = some d
  bound : v.witness r = true
  input : r.network = some i
  width : i < 2^32
  output : r.output = i

structure Complete (v : Verifier) (b : Block) (pin : Pin) (rs : List Committed)
    (ds : List Delivery) : Prop where
  global : b.cut.global = true
  height : 2 ≤ b.cut.pin.height
  pinned : b.cut.pin = pin
  records : rs.length = ds.length
  inputs : b.inputs = ds.length
  outputs : b.outputs = ds.length
  count : ds.length < 2^64
  distinct : (ds.map Delivery.payload).Nodup
  atRow : ∀ (i : Nat) (r : Committed) (d : Delivery), rs[i]? = some r → ds[i]? = some d →
    Verified v b r d i

variable {v : Verifier} {b : Block} {pin : Pin} {rs : List Committed}
  {ds : List Delivery} {indices : List Nat} {r : Committed} {d : Delivery} {i : Nat}

theorem verify_iff : verify v b r d = some i ↔
    v.included b r = true ∧ r.external = some d ∧ v.witness r = true ∧ r.network = some i := by
  rcases d with ⟨p,s⟩
  cases ext : r.external with
  | none => simp [verify,ext]
  | some tx =>
    rcases tx with ⟨q,t⟩
    cases hv : v.included b r <;> cases hw : v.witness r <;>
      simp [verify,ext,hv,hw] <;> grind

theorem exact : authenticate v b pin rs ds = some indices ↔
    Complete v b pin rs ds ∧ indices = List.range ds.length := by
  unfold authenticate
  constructor
  · intro ok
    split at ok
    next pinOk =>
      obtain ⟨scope,rest⟩ := Bool.and_eq_true_iff.mp pinOk
      obtain ⟨height,pinned⟩ := of_decide_eq_true rest
      obtain ⟨sel,all⟩ := Option.filter_eq_some_iff.mp ok
      obtain ⟨rows,_,distinct,_,atPos⟩ := ReceiptOrder.exact.mp sel
      obtain ⟨bound,inputs,outputs,rfl,positions⟩ := of_decide_eq_true all
      refine ⟨⟨scope,height,pinned,rows,inputs.symm.trans rows,outputs.symm.trans
        (inputs.symm.trans rows),rows ▸ bound,distinct,?_⟩,by rw [rows]⟩
      intro j x y rx dy
      have hj := (List.getElem?_eq_some_iff.mp rx).choose
      have hit : (List.range rs.length)[j]? = some j := by simp [hj]
      obtain ⟨found,width⟩ := atPos j x y j rx dy hit
      obtain ⟨proof,ext,witness,input⟩ := verify_iff.mp found
      have out := congrArg (fun xs => xs[j]?) positions
      simp only [List.getElem?_map,rx,Option.map_some,hit,Option.some.injEq] at out
      exact ⟨proof,ext,witness,input,width,out⟩
    next => contradiction
  · rintro ⟨h,rfl⟩
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨h.global,decide_eq_true ⟨h.height,h.pinned⟩⟩)]
    apply Option.filter_eq_some_iff.mpr
    constructor
    · refine ReceiptOrder.exact.mpr ⟨h.records,List.length_range,h.distinct,
        List.pairwise_lt_range,?_⟩
      intro j x y k rx dy ix
      have hj := (List.getElem?_eq_some_iff.mp dy).choose
      simp [hj] at ix
      subst k
      have row := h.atRow j x y rx dy
      exact ⟨verify_iff.mpr ⟨row.proof,row.external,row.bound,row.input⟩,row.width⟩
    · apply decide_eq_true
      refine ⟨by rw [h.records]; exact h.count,h.records.trans h.inputs.symm,
        h.inputs.trans h.outputs.symm,by rw [h.records],?_⟩
      apply List.ext_getElem (by simp)
      intro j left _
      have jr : j < rs.length := by simpa using left
      have jd : j < ds.length := h.records ▸ jr
      rw [List.getElem_map,List.getElem_range]
      exact (h.atRow j _ _ (List.getElem?_eq_getElem jr) (List.getElem?_eq_getElem jd)).output

theorem position (ok : Complete v b pin rs ds) (hit : ds[i]? = some d) :
    ∃ x, rs[i]? = some x ∧ Verified v b x d i := by
  have bound : i < rs.length := by
    rw [ok.records]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨_,List.getElem?_eq_getElem bound,ok.atRow _ _ _ (List.getElem?_eq_getElem bound) hit⟩

theorem covered (ok : Complete v b pin rs ds) :
    (i < b.inputs ∨ i < b.outputs) ↔
      ∃ x y, rs[i]? = some x ∧ ds[i]? = some y ∧ Verified v b x y i := by
  rw [ok.inputs,ok.outputs,or_self]
  constructor
  · intro hj
    obtain ⟨x,rx,proof⟩ := position ok (List.getElem?_eq_getElem hj)
    exact ⟨x,_,rx,List.getElem?_eq_getElem hj,proof⟩
  · rintro ⟨_,_,_,dy,_⟩
    exact (List.getElem?_eq_some_iff.mp dy).choose

end SoraSwap.ReceiptSelection
