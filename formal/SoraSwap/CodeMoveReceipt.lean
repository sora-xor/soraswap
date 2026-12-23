/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveBatch

/-!
Resolve the entire event list, including the comparisons and storage
keys that can be observed before a skip or a failure. Keep an abort as
a receipt. A malformed publication is a decoding error.
-/
namespace SoraSwap.CodeMoveReceipt
open CodeMoveSpec
open CodeMoveMachine (Event End Result)
open CodeMoveTrace (trace finish checks token units packet)
open CodeMoveDecode (asset quantity decode)
open CodeMoveImage (Bundle)
open CodePolicy (Loaded)

inductive Item (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | quantity (q : Nat)
  | whole (z : Int)
  | scope (value : Nat)
  | table (index : Nat)
  | lookup (field : Nat) (key : Option String)
  | convert
  | allocate
  | write (op : Ledger.Op n)
  deriving DecidableEq

structure Receipt (n : Nat) where
  kind : Kind
  final : End
  values : List (Item n)
  deriving DecidableEq

variable {n : Nat} {files : List Loaded} {h : Host} {c : Call n}

def resolve (h : Host) (c : Call n) : Event → Option (Item n)
  | .publish .src => some (.account c.source)
  | .publish .dst => some (.account c.destination)
  | .publish .whole => some (.whole c.whole)
  | .publish (.raw i) => some (.scope i)
  | .publish (.lit i) => some (.table i)
  | .publish cell => ((asset h c cell).map Item.asset).or
      ((quantity h c cell).map Item.quantity)
  | .lookup field => some (.lookup field (if field = 33 ∨ field = 23 then some c.market else none))
  | .convert => some .convert
  | .allocate => some .allocate
  | .transfer p => (decode h c p).map Item.write

def read (h : Host) (c : Call n) (r : Result) : Option (Receipt n) := do
  return ⟨c.kind,r.final,← r.log.mapM (resolve h c)⟩

def capture (files : List Loaded) (h : Host) (c : Call n) :=
  (CodeMoveBatch.observe files h c).bind (read h c)

def accounts (c : Call n) : List (Item n) := [.account c.source,.account c.destination]

def before (h : Host) (c : Call n) : List (Item n) :=
  let apart := decide (c.source ≠ c.destination)
  match c.kind with
  | .margin =>
    [.lookup 33 (some c.market)] ++ if h.asset c.market then
      [.lookup 23 (some c.market)] ++ if h.vault c.market then
        [.lookup 33 (some c.market),.allocate] else []
    else []
  | .cover => accounts c ++ if apart then [.lookup 46 none] else []
  | .operators => accounts c
  | .options => if 0 < c.quantity then
      accounts c ++ if apart then [.lookup 50 none] else []
    else []
  | .perps => if 0 < c.whole then
      accounts c ++ if apart then [.whole c.whole,.convert,.allocate] else []
    else []
  | _ => if 0 < c.quantity then accounts c else []

def projected (h : Host) (c : Call n) : Receipt n :=
  let tbl := (CodeMoveBlocks.site c.kind).table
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
      rw [resolve,CodeMoveDecode.resolved e]; rfl
    simp only [finish,read,List.mapM_append,prefix_values,List.mapM_cons,publish_asset e,
      publish_units e,write,List.append_assoc]
    rfl
  | skip | reject =>
    simp only [finish,read,List.mapM_append,prefix_values]
    rfl

theorem captured (ok : Bundle files) (h : Host) (c : Call n) :
    capture files h c = some (projected h c) := by
  rw [capture,CodeMoveBatch.observed ok]
  exact exact_read h c

end SoraSwap.CodeMoveReceipt
