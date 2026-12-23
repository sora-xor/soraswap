/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PerpsPosted

/-!
Index a liquidation scan by its actual transfers. A closed position may
pay the keeper, the owner, both or neither. A scan cursor or an index in
the list of closed positions is therefore insufficient to name the row.
-/
namespace SoraSwap.LiquidationControl
open LiquidationPass (Receipt Terms Funds)
open LiquidationPass.Projection (journal action selected)
open ActivePositions.Projection (Table scan)
open PerpsPosted (Manager State terms scanned)

variable {n : Nat} {m : Terms n} {rows : List Receipt} {i : Nat} {op : Ledger.Op n}

def legs (m : Terms n) (row : Receipt) :=
  Liquidation.Projection.payments m.asset m.vault m.keeper (m.owner row.id) row.result

def ids (m : Terms n) (rows : List Receipt) :=
  rows.flatMap fun row => (legs m row).map fun _ => row.id

theorem length (m : Terms n) (rows : List Receipt) :
    (ids m rows).length = (journal m rows).length := by
  simp only [ids,journal,legs,List.length_flatMap,List.length_map]

def Role (m : Terms n) (row : Receipt) (i : Nat) (op : Ledger.Op n) :=
  (i = 0 ∧ 0 < row.result.keeper ∧
    op = ⟨m.asset,.transfer m.vault m.keeper (row.result.keeper * 10^28)⟩) ∨
  (i = (if 0 < row.result.keeper then 1 else 0) ∧ 0 < row.result.residual ∧
    op = ⟨m.asset,.transfer m.vault (m.owner row.id) (row.result.residual * 10^28)⟩)

theorem role {row : Receipt} (hit : (legs m row)[i]? = some op) : Role m row i op := by
  unfold Role
  cases i with
  | zero =>
    by_cases k : 0 < row.result.keeper
    · simp [legs,Liquidation.Projection.payments,PerpsFunding.send,k] at hit
      exact .inl ⟨rfl,k,hit.symm⟩
    by_cases r : 0 < row.result.residual
    · simp [legs,Liquidation.Projection.payments,PerpsFunding.send,k,r] at hit
      exact .inr ⟨by simp [k],r,hit.symm⟩
    simp [legs,Liquidation.Projection.payments,PerpsFunding.send,k,r] at hit
  | succ j =>
    by_cases k : 0 < row.result.keeper <;> by_cases r : 0 < row.result.residual <;>
      simp [legs,Liquidation.Projection.payments,PerpsFunding.send,k,r] at hit
    cases j with
    | zero => exact .inr ⟨by simp [k],r,Option.some.inj hit.symm⟩
    | succ j => simp at hit

def At (m : Terms n) (rows : List Receipt) (i : Nat) (op : Ledger.Op n) (id : Nat) :=
  ∃ before row after index,
    rows = before ++ row :: after ∧ i = (journal m before).length + index ∧
    row.id = id ∧ (legs m row)[index]? = some op ∧ Role m row index op

theorem atIndex (hit : (journal m rows)[i]? = some op) :
    ∃ id, (ids m rows)[i]? = some id ∧ At m rows i op id := by
  induction rows generalizing i with
  | nil => simp [journal] at hit
  | cons row rows ih =>
    change (legs m row ++ journal m rows)[i]? = some op at hit
    change ∃ id, ((legs m row).map (fun _ => row.id) ++ ids m rows)[i]? = some id ∧ _
    by_cases here : i < (legs m row).length
    · rw [List.getElem?_append_left here] at hit
      refine ⟨row.id,?_,[],row,rows,i,rfl,by simp [journal],rfl,hit,role hit⟩
      rw [List.getElem?_append_left (by simpa only [List.length_map]),List.getElem?_map,hit]
      rfl
    have later := Nat.le_of_not_gt here
    rw [List.getElem?_append_right later] at hit
    obtain ⟨id,eq,before,r,after,j,split,pos,who,paid,kind⟩ := ih hit
    refine ⟨id,?_,row :: before,r,after,j,by simp [split],?_,who,paid,kind⟩
    · rw [List.getElem?_append_right (by simpa only [List.length_map] using later),
        List.length_map,eq]
    change i = (legs m row ++ journal m before).length + j
    rw [List.length_append]
    omega

theorem selectedAt (table : Table) (limit : Nat) (funds : Funds)
    (hit : (journal m (selected m table limit funds).rows)[i]? = some op) :
    let paid := (selected m table limit funds).rows
    ∃ id, (ids m paid)[i]? = some id ∧ At m paid i op id ∧
      id ∈ (scan table limit).ids ∧ action m id = 3 := by
  obtain ⟨id,eq,loc⟩ := atIndex hit
  refine ⟨id,eq,loc,?_⟩
  have mem : id ∈ (selected m table limit funds).rows.map Receipt.id := by
    obtain ⟨before,row,after,_,split,_,who,_⟩ := loc
    exact List.mem_map.mpr ⟨row,by simp [split],who⟩
  rw [selected,LiquidationPass.identities] at mem
  exact ⟨(List.mem_filter.mp mem).1,beq_iff_eq.mp (List.mem_filter.mp mem).2⟩

def positions (c : Manager n) (s : State n) (actor : Fin n) (now limit : Nat) (native : Bool) :=
  let m := terms c s.book actor now native
  ids m (selected m s.book.table limit s.book.funds).rows

theorem count (c : Manager n) (s : State n) (actor : Fin n) (now limit : Nat) (native : Bool) :
    (positions c s actor now limit native).length =
      (scanned c s.book actor now limit native).2.length :=
  length _ _

theorem scannedAt (c : Manager n) (s : State n) (actor : Fin n) (now limit : Nat) (native : Bool)
    (hit : (scanned c s.book actor now limit native).2[i]? = some op) :
    let m := terms c s.book actor now native
    ∃ id, (positions c s actor now limit native)[i]? = some id ∧
      At m (selected m s.book.table limit s.book.funds).rows i op id ∧
      id ∈ (scan s.book.table limit).ids ∧ action m id = 3 :=
  selectedAt (m := terms c s.book actor now native) s.book.table limit s.book.funds hit

end SoraSwap.LiquidationControl
