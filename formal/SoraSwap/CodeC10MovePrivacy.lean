/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Moves
import SoraSwap.CodeMoveReceipt

/-! Resolve all logged publications, state lookups, allocation and
conversion events, aborts and payments with the C10 fields and PCs.
Comparisons read the arguments of the current call. The observation
below leaves their internal Boolean results out of the event stream. -/
namespace SoraSwap.CodeC10MovePrivacy
open CodeC10Special (Bundle site trace checks packet token units finish)
open CodeC10SpecialEffects (decode)
open CodeC10Policy (Loaded)
open CodeMoveSpec
open CodeMoveMachine (Event Result)
open CodeMoveDecode (asset quantity)
open CodeMoveReceipt (Item Receipt)
open CodeMoveLedger (Reads)

variable {n : Nat} {h g : Host} {c : Call n} {files : List Loaded}

def resolve (h : Host) (c : Call n) : Event → Option (Item n)
  | .publish .src => some (.account c.source)
  | .publish .dst => some (.account c.destination)
  | .publish .whole => some (.whole c.whole)
  | .publish (.raw i) => some (.scope i)
  | .publish (.lit i) => some (.table i)
  | .publish cell => ((asset h c cell).map Item.asset).or
      ((quantity h c cell).map Item.quantity)
  | .lookup field => some (.lookup field (if field = 24 ∨ field = 21 then some c.market else none))
  | .convert => some .convert
  | .allocate => some .allocate
  | .transfer p => (decode h c p).map Item.write

def read (h : Host) (c : Call n) (r : Result) : Option (Receipt n) := do
  return ⟨c.kind,r.final,← r.log.mapM (resolve h c)⟩

def capture (files : List Loaded) (h : Host) (c : Call n) :=
  (CodeC10SpecialEffects.observe files h c).bind (read h c)

def accounts (c : Call n) : List (Item n) := [.account c.source,.account c.destination]

def before (h : Host) (c : Call n) : List (Item n) :=
  let apart := decide (c.source ≠ c.destination)
  match c.kind with
  | .margin =>
    [.lookup 24 (some c.market)] ++ if h.asset c.market then
      [.lookup 21 (some c.market)] ++ if h.vault c.market then
        [.lookup 24 (some c.market),.allocate] else []
    else []
  | .cover => accounts c ++ if apart then [.lookup 46 none] else []
  | .operators => accounts c
  | .options => if 0 < c.quantity then
      accounts c ++ if apart then [.lookup 40 none] else []
    else []
  | .perps => if 0 < c.whole then
      accounts c ++ if apart then [.whole c.whole,.convert,.allocate] else []
    else []
  | _ => if 0 < c.quantity then accounts c else []

def projected (h : Host) (c : Call n) : Receipt n :=
  let tbl := (site c.kind).table
  match outcome h c with
  | .skip => ⟨c.kind,.returned,before h c⟩
  | .reject id => ⟨c.kind,.aborted tbl id,before h c ++ [.table tbl]⟩
  | .send => ⟨c.kind,.returned,before h c ++ accounts c ++
      [.asset (selected h c),.quantity (amount h c),.scope 0,.write (op h c)]⟩

set_option maxHeartbeats 2400000 in
theorem prefix_values (h : Host) (c : Call n) :
    (checks c.kind (flags h c)).mapM (resolve h c) = some (before h c) := by
  cases k : c.kind <;> simp [checks,before,flags,k]
  all_goals repeat' first | rfl | split

theorem publish_asset (yes : outcome h c = .send) :
    resolve h c (.publish (token c.kind)) = some (.asset (selected h c)) := by
  cases k : c.kind
  case margin =>
    simp only [token, resolve, asset, (margin_send k yes).2.2.1]
    rfl
  all_goals simp [token,selected,k] <;> rfl

theorem publish_units (yes : outcome h c = .send) :
    resolve h c (.publish (units c.kind)) = some (.quantity (amount h c)) := by
  by_cases k : c.kind = .perps
  · simp only [units, k, ↓reduceIte, resolve, asset, quantity, (perps_send k yes).2.2.1]
    rfl
  · simp [units,k,amount]
    rfl

theorem exact_read (h : Host) (c : Call n) :
    read h c (trace c.kind (flags h c)) = some (projected h c) := by
  unfold trace
  change read h c (finish _ _ (outcome h c)) = _
  unfold projected
  cases e : outcome h c with
  | send =>
    have write : resolve h c (.transfer (packet c.kind)) = some (.write (op h c)) := by
      rw [resolve,CodeC10SpecialEffects.resolved e]; rfl
    simp only [finish,read,List.mapM_append,prefix_values,List.mapM_cons,publish_asset e,
      publish_units e,write,List.append_assoc]
    rfl
  | skip | reject =>
    simp only [finish,read,List.mapM_append,prefix_values]
    rfl

theorem captured (ok : Bundle files) (h : Host) (mem : c.kind ∈ CodeC10Special.kinds) :
    capture files h c = some (projected h c) := by
  rw [capture,CodeC10SpecialEffects.observed ok mem]
  exact exact_read h c

theorem sameReads (same : Reads h g c) : before h c = before g c := by
  cases k : c.kind <;> simp [before,Reads,k] at same ⊢
  obtain ⟨a,v,_⟩ := same
  cases e : h.asset c.market
  · simp [← a,e]
  · simp [← a,e,v e]

theorem independent (ok : Bundle files) (mem : c.kind ∈ CodeC10Special.kinds)
    (same : Reads h g c) : capture files h c = capture files g c := by
  obtain ⟨branch,send⟩ := CodeMoveLedger.reads same
  rw [captured ok h mem,captured ok g mem,projected,projected,← branch,sameReads same]
  cases e : outcome h c with
  | skip | reject => rfl
  | send =>
    have effect := send e
    have data := effect
    simp [op] at data
    rw [effect,data.1,data.2]

/-- Preserve the richer comparison log on ordinary helpers. On the
specialized side the observation contains the resolved event values. -/
def observe (files : List Loaded) (h : Host) (c : Call n) :
    Option (CodeEpochMachine.Result ⊕ Receipt n) :=
  match CodeC10Moves.common c.kind with
  | some j => (CodeC10Guarded.observe files (CodeC10Moves.request j c)
      (CodeC10Moves.answers j c)).map Sum.inl
  | none => (capture files h c).map Sum.inr

theorem observed (ok : CodeC10Moves.Bundle files) (h : Host) (c : Call n) :
    observe files h c = some (match CodeC10Moves.common c.kind with
      | some j => .inl (CodeC10Moves.request j c).result
      | none => .inr (projected h c)) := by
  unfold observe
  cases eq : CodeC10Moves.common c.kind with
  | some j => simp only [CodeC10Guarded.observed ok.guarded (CodeC10Moves.honest j c),
      Option.map_some]
  | none =>
    have mem := CodeC10Moves.classified c.kind
    simp [eq] at mem
    simp only [captured ok.special h mem,Option.map_some]

theorem one (ok : CodeC10Moves.Bundle files) (same : Reads h g c) :
    observe files h c = observe files g c := by
  unfold observe
  cases eq : CodeC10Moves.common c.kind
  case some => rfl
  case none =>
    have mem := CodeC10Moves.classified c.kind
    simp [eq] at mem
    simp only [independent ok.special mem same]

/-- Evaluate each supplied capture, including refused calls. This does
not imply a runtime continues past an abort. -/
theorem isolated (ok : CodeC10Moves.Bundle files) {xs : List (Call n)}
    (same : ∀ c ∈ xs, Reads h g c) :
    xs.map (observe files h) = xs.map (observe files g) ∧
    xs.map (CodeC10Moves.dispatch files h) = xs.map (CodeC10Moves.dispatch files g) := by
  refine ⟨List.map_congr_left fun x mem => one ok (same x mem),?_⟩
  apply List.map_congr_left
  intro x mem
  obtain ⟨branch,send⟩ := CodeMoveLedger.reads (same x mem)
  rw [CodeC10Moves.dispatched ok,CodeC10Moves.dispatched ok,
    CodeMoveDecode.proposal,CodeMoveDecode.proposal,← branch]
  cases e : outcome h x <;> simp [send,e]

end SoraSwap.CodeC10MovePrivacy
