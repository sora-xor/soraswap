/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.LiquidationControl

/-!
Label the market payments at their projected write sites. Modification
uses the signed margin delta and receipt width. For scans retain the row
ID on both payouts, even if keeper and owner are the same account.
-/
namespace SoraSwap.MarketBranches
open PerpsPosted
open AssetPath (Code Site Runs paths rounds)
open PositionMargin (Adjustment Effects)
open PositionMargin.Projection (payments)
open LiquidationPass (Terms Receipt)
open LiquidationPass.Projection (journal selected)
open Ledger (Op)

variable {n : Nat} {actor : Fin n} {c : Manager n} {s v : State n}
  {d : PostedHistory.Policy n} {a : AssetPermit.Approval n} {r : Route} {x : MultiSigner.Call n}
  {id requested : Nat} {size delta : Int}

def label (name : String) (tail : List String) : Site :=
  ⟨"perps.perps_engine.move_asset_if_needed#0" :: ("perps.perps_engine." ++ name) :: tail,0,.transfer⟩

/-- `modify_position` pays through one call of this helper. -/
def change := ["perps.perps_engine.apply_margin_change#0",Route.modify.name]

def edit (delta : Int) (width : Nat) : Option (List Site) :=
  let profit := label "settle_collateral#0" change
  let margin := if delta > 0 then [label "collect_collateral#1" change]
    else if delta < 0 then [label "settle_collateral#2" change] else []
  if width = margin.length then some margin
  else if width = margin.length + 1 then some (profit :: margin) else none

def portion (q : Nat) (site : Site) := if 0 < q then [site] else []

def modification (adj : Adjustment) :=
  portion adj.profit (label "settle_collateral#0" change) ++
  portion adj.deposit (label "collect_collateral#1" change) ++
  portion adj.withdrawal (label "settle_collateral#2" change)

def modifyBody := AssetRoutes.«perps.perps_engine.modify_position»

theorem projected (adj : Adjustment) :
    Runs Route.modify.name modifyBody (modification adj) := by
  rw [← AssetPath.exact_sites]
  unfold modification portion
  split <;> split <;> split <;> decide +kernel

theorem signed {adj : Adjustment} {change : Int} {acc : PerpsFunding.Accrual}
    (effects : Effects acc change delta adj) (asset : Ledger.Asset) (vault owner : Fin n) :
    edit delta (payments asset vault owner adj).length = some (modification adj) ∧
    (modification adj).length = (payments asset vault owner adj).length ∧
    (payments asset vault owner adj).length ≤ 2 := by
  obtain ⟨dep,out⟩ := effects.legs
  by_cases pos : 0 < delta <;> by_cases neg : delta < 0 <;> try omega
  all_goals
    have one : 0 < adj.deposit ↔ 0 < delta := by omega
    have two : 0 < adj.withdrawal ↔ delta < 0 := by omega
    by_cases p : 0 < adj.profit <;>
      simp [edit,modification,portion,payments,PerpsFunding.send,p,one,two,pos,neg]

theorem modified (app : Applied d c s x v a r actor (.modify id size delta requested))
    (safe : Ready c s) :
    r = .modify ∧ a.ticket.args.lookup "margin_delta" = some delta.repr ∧
    ∃ adj, x.inv.ops = payments c.asset c.vault actor adj ∧
      edit delta x.inv.ops.length = some (modification adj) ∧
      (modification adj).length = x.inv.ops.length ∧
      x.inv.ops.length ≤ 2 ∧ Runs Route.modify.name modifyBody (modification adj) := by
  obtain ⟨adj,_,_,_,_,_,effects,_,_,paid,_⟩ := app.modified safe
  obtain ⟨read,width,cap⟩ := signed effects c.asset c.vault actor
  refine ⟨?_,?_,adj,paid,paid ▸ read,paid ▸ width,paid ▸ cap,projected _⟩
  all_goals
    have fields := app.fields
    cases r <;> simp [Fields] at fields
  · rfl
  exact fields.2.2.1

def root (native : Bool) := if native then Route.tick.name else Route.liquidate.name

def body (native : Bool) :=
  if native then AssetRoutes.«perps.perps_engine.native_lifecycle_tick»
  else AssetRoutes.«perps.perps_engine.run_liquidation_pass»

def candidate (native : Bool) : Code :=
  if native then .call "perps.perps_engine.process_liquidation_candidate_native#0"
    AssetRoutes.«perps.perps_engine.process_liquidation_candidate_native»
  else .call "perps.perps_engine.process_liquidation_candidate#0"
    AssetRoutes.«perps.perps_engine.process_liquidation_candidate»

def keeper := label "settle_collateral#0" ["perps.perps_engine.liquidate_position#0",
  "perps.perps_engine.process_liquidation_candidate#0",Route.liquidate.name]

def owner (native : Bool) :=
  if native then label "settle_collateral#0" ["perps.perps_engine.liquidate_position_native#0",
    "perps.perps_engine.process_liquidation_candidate_native#0",Route.tick.name]
  else label "settle_collateral#1" ["perps.perps_engine.liquidate_position#0",
    "perps.perps_engine.process_liquidation_candidate#0",Route.liquidate.name]

def sites (native : Bool) (row : Receipt) :=
  portion row.result.keeper keeper ++ portion row.result.residual (owner native)

def word (native : Bool) (rows : List Receipt) := rows.flatMap (sites native)

def OnlyOwner (native : Bool) (rows : List Receipt) :=
  native = true → ∀ row ∈ rows, row.result.keeper = 0

private theorem parsed {native : Bool} {w : List Site}
    (hit : ([],AssetPath.Flow.next) ∈
      AssetPath.parse _root_.id [root native] (candidate native) w) :
    paths [root native] (candidate native) w .next := by
  obtain ⟨xs,yes,eq⟩ := (AssetPath.parser _root_.id _ _ _ _ _).mp hit
  simp at eq
  exact eq.symm ▸ yes

theorem one (native : Bool) (row : Receipt)
    (guard : native = true → row.result.keeper = 0) :
    paths [root native] (candidate native) (sites native row) .next := by
  apply parsed
  cases native
  · unfold sites portion
    split <;> split <;> decide +kernel
  · simp only [sites,guard rfl,portion,Nat.lt_irrefl,↓reduceIte,List.nil_append]
    split <;> decide +kernel

theorem scans (native : Bool) (rows : List Receipt) (k : Nat)
    (cap : rows.length ≤ k) (zero : OnlyOwner native rows) :
    rounds true (paths [root native] (candidate native)) k (word native rows) .next := by
  induction k generalizing rows with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    subst rows
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases h : rows.reverse with
    | nil =>
      have eq : rows = [] := by simpa using congrArg List.reverse h
      subst rows
      refine ⟨[],.next,[],rfl,ih [] (by simp) zero,.inr ?_⟩
      apply parsed
      cases native <;> decide +kernel
    | cons row rev =>
      let prev := rev.reverse
      have eq : rows = prev ++ [row] := by simpa [prev] using congrArg List.reverse h
      subst rows
      change (prev ++ [row]).length ≤ k+1 at cap
      simp only [List.length_append,List.length_cons,List.length_nil] at cap
      refine ⟨word native prev,.next,sites native row,by simp [word],
        ih prev (by omega) (fun h r mem => zero h r (by simp [mem])),.inr ?_⟩
      exact one native row (fun h => zero h row (by simp))

theorem route (native : Bool) (rows : List Receipt) (cap : rows.length ≤ 4)
    (zero : OnlyOwner native rows) : Runs (root native) (body native) (word native rows) := by
  have ok := scans native rows 4 cap zero
  let w := word native rows
  have pass : paths [root native] (.upto 4 (candidate native)) w .next :=
    ⟨w,.next,[],by simp,ok,rfl,rfl⟩
  cases native
  · exact ⟨w,.returned,[],by simp [w],⟨w,.next,[],by simp,pass,rfl,rfl⟩,rfl,rfl⟩
  · exact ⟨w,.next,[],by simp [w],⟨[],.next,_,rfl,.inr ⟨rfl,rfl⟩,
      [],.next,_,rfl,.inr ⟨rfl,rfl⟩,[],.next,_,rfl,.inr ⟨rfl,rfl⟩,
      .inl (.inl pass)⟩,rfl,rfl⟩

/-- Each positive payment gets its own site and row. This lets a consumer
    retain the role even when both destinations and amounts coincide. -/
def item (m : Terms n) (row : Receipt) (q : Nat) (dst : Fin n) (site : Site) :
    List (Nat × Site × Op n) :=
  if 0 < q then [(row.id,site,⟨m.asset,.transfer m.vault dst (q * 10^28)⟩)] else []

def details (m : Terms n) (rows : List Receipt) :=
  rows.flatMap fun row =>
    item m row row.result.keeper m.keeper keeper ++
    item m row row.result.residual (m.owner row.id) (owner m.native)

theorem projections (m : Terms n) (rows : List Receipt) :
    (details m rows).map Prod.fst = LiquidationControl.ids m rows ∧
    (details m rows).map (fun i => i.2.1) = word m.native rows ∧
    (details m rows).map (fun i => i.2.2) = journal m rows := by
  induction rows with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons row rows ih =>
    obtain ⟨first,second,third⟩ := ih
    simp only [details,LiquidationControl.ids,word,journal] at first second third ⊢
    by_cases k : 0 < row.result.keeper <;> by_cases h : 0 < row.result.residual <;>
      simp only [List.flatMap_cons,List.map_append,first,second,third] <;>
      simp [item,sites,portion,LiquidationControl.legs,Liquidation.Projection.payments,
        PerpsFunding.send,k,h]

theorem scanned {action : Action n} (app : Applied d c s x v a r actor action)
    (safe : Ready c s) (path : action = .tick ∨ ∃ market cap, action = .liquidate market cap) :
    ∃ limit native, action = scanAction c limit native ∧ r.name = root native ∧
      let m := terms c s.book actor v.slot native
      let rows := (selected m s.book.table limit s.book.funds).rows
      let info := details m rows
      (rows.map Receipt.id).Nodup ∧ rows.length ≤ 4 ∧ OnlyOwner native rows ∧
      info.map Prod.fst = LiquidationControl.ids m rows ∧
      info.map (fun i => i.2.2) = x.inv.ops ∧
      Runs (root native) (body native) (info.map fun i => i.2.1) := by
  obtain ⟨limit,native,eq,allowed,_,_,paid,accounted,unique,_⟩ := app.scanned safe path
  let m := terms c s.book actor v.slot native
  let rows := (selected m s.book.table limit s.book.funds).rows
  have zero : OnlyOwner native rows := fun h row mem => ((accounted.budgets row mem).2.2.1 h)
  have size : rows.length ≤ min limit s.book.table.count := by
    unfold rows
    rw [← ActivePositions.scan_size s.book.table allowed.2.1, ← List.length_map (f := Receipt.id),
      selected, LiquidationPass.identities]
    exact List.length_filter_le ..
  have cap : rows.length ≤ 4 := Nat.le_trans size (Nat.le_trans (Nat.min_le_left ..) allowed.2.1)
  obtain ⟨ids,sites,ops⟩ := projections m rows
  refine ⟨limit,native,eq,?_,unique,cap,zero,ids,ops.trans paid.symm,?_⟩
  · have fields := app.fields
    rw [eq] at fields
    cases native <;> cases r <;> simp [scanAction,Fields] at fields <;> rfl
  rw [sites]
  exact route native rows cap zero

end SoraSwap.MarketBranches
