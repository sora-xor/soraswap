/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.SiteMachine
import SoraSwap.BridgePosted

/-!
Local operations of lock_to_remote and finalize_inbound. Once the method
is known, the operation kinds distinguish all projected paths. The
posted model checks one payment and excludes a release to the vault
itself. Remote messages and native route escrow are outside this model.
-/
namespace SoraSwap.BridgeBranches
open BridgePosted
open AssetPath (Code Site Runs Rule kinds)
open AssetIntent (Ticket)
open PostedHistory (Policy Batch Approved)
open Settlement (Call Registry operation)
open Ledger (Op)

variable {n : Nat} {c : Manager n} {s z : State n} {d : Policy n} {b : Batch n}
  {incoming : Bool} {w v : List Site} {ks : List AssetAccess.Op}
  {t : Ticket} {ρ : AssetInstruction.Resolution n} {ops : List (Op n)}
  {e : Call n} {r : Registry n} {o : Op n}

def method (incoming : Bool) : Route := if incoming then .finalize else .lock

def body (incoming : Bool) : Code :=
  if incoming then AssetRoutes.«bridge.sccp_bridge.finalize_inbound»
  else AssetRoutes.«bridge.sccp_bridge.lock_to_remote»

def site (incoming home : Bool) : Site :=
  let helper := if incoming then "bridge.sccp_bridge.settle_inbound#0"
                else "bridge.sccp_bridge.spend_outbound#0"
  let stack := [helper,(method incoming).name]
  if home then ⟨"bridge.sccp_bridge.move_asset_if_needed#0" :: stack,0,.transfer⟩
  else ⟨stack,0,if incoming then .mint else .burn⟩

def recover (incoming : Bool) : List AssetAccess.Op → Option (List Site)
  | [] => some []
  | [.transfer] => some [site incoming true]
  | [.mint] => if incoming then some [site true false] else none
  | [.burn] => if incoming then none else some [site false false]
  | _ => none

theorem paths (incoming : Bool) (w : List Site) :
    Runs (method incoming).name (body incoming) w ↔ w = [] ∨ ∃ home, w = [site incoming home] := by
  have all : SiteMachine.words (method incoming).name (body incoming) =
      [[site incoming true],[],[site incoming false]] := by cases incoming <;> decide +kernel
  rw [← SiteMachine.words_iff,all]
  simp [Bool.exists_bool]
  grind

theorem recover_iff :
    recover incoming ks = some w ↔ Runs (method incoming).name (body incoming) w ∧
      w.map Site.kind = ks := by
  rw [paths]
  constructor
  · intro ok
    cases incoming <;> unfold recover at ok <;> split at ok <;> cases ok <;>
      simp [site]
  rintro ⟨rfl|⟨home,rfl⟩,rfl⟩
  · rfl
  cases home <;> cases incoming <;> rfl

theorem unique (left : Runs (method incoming).name (body incoming) w)
    (right : Runs (method incoming).name (body incoming) v)
    (equal : w.map Site.kind = v.map Site.kind) : w = v :=
  Option.some.inj ((recover_iff.mpr ⟨left,equal⟩).symm.trans (recover_iff.mpr ⟨right,rfl⟩))

theorem bindings (incoming home : Bool) :
    (AssetBinding.bind AssetBindings.all (site incoming home)).any (fun b =>
      decide (b.write.kind = (site incoming home).kind ∧
        AssetOperands.reference (method incoming).signature b "amount" = some "amount")) = true := by
  cases incoming <;> cases home <;> decide +kernel

theorem aligned (run : Runs (method incoming).name (body incoming) w)
    (ok : AssetAlignment.align AssetBindings.all ρ t w ops = true) :
    recover incoming (kinds ops) = some w := by
  refine recover_iff.mpr ⟨run,?_⟩
  have paired := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have size := AssetAlignment.sizes paired
  rcases (paths ..).mp run with rfl|⟨home,rfl⟩
  · rw [List.length_eq_zero_iff.mp size.symm]; rfl
  cases ops with
  | nil => simp at size
  | cons o ops =>
    have empty := List.length_eq_zero_iff.mp (Nat.succ.inj size.symm)
    subst ops
    have head := (Bool.and_eq_true_iff.mp paired).1
    rw [Option.any_eq_true] at head
    obtain ⟨b,seen,checks⟩ := head
    have matched := AssetOperands.checked (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp checks).1).1
    have actual := bindings incoming home
    simp only [seen,Option.any_some,decide_eq_true_eq] at actual
    exact congrArg (fun k => [k]) (actual.1.symm.trans matched.kind)

def domestic (r : Registry n) (e : Call n) := decide (r.homeDomain (r.key e.route) = 0)

def expected (r : Registry n) (e : Call n) : Op n :=
  let k := r.key e.route
  let vault := r.vault k
  ⟨r.asset k,match e.direction with
    | .send sender _ =>
      if domestic r e then .transfer sender vault e.amount else .burn sender e.amount
    | .receive _ recipient =>
      if domestic r e then .transfer vault recipient e.amount else .mint recipient e.amount⟩

theorem omitted :
    operation r e = none ↔ domestic r e = true ∧
      ∃ caller, e.direction = .receive caller (r.vault (r.key e.route)) := by
  cases dir : e.direction <;> simp [operation,domestic,dir] <;> grind

/-- This local state transition has an empty word and cannot be a posted
    payment. The consumed ID and retired liability still change. -/
theorem vaultReturn {before after : Settlement.State n} {controls : Settlement.Controls n}
    {auth : Ledger.Admit n} (ok : Settlement.settle r controls auth before e = some after)
    (empty : operation r e = none) :
    e.direction = .receive controls.proofAuthority (r.vault (r.key e.route)) ∧
    before.consumed e.id = false ∧ after.consumed e.id = true ∧
    0 < e.amount ∧ after.locked (r.key e.route) + e.amount = before.locked (r.key e.route) ∧
    after.ledger = before.ledger ∧ Runs Route.finalize.name (body true) [] := by
  obtain ⟨home,caller,dir⟩ := omitted.mp empty
  have localAsset := of_decide_eq_true home
  obtain ⟨rfl,fresh,used,_⟩ := Settlement.incoming_guard ok dir
  refine ⟨dir,fresh,used,(Settlement.route_guard ok).2.2.2,?_,?_,(paths true []).mpr (.inl rfl)⟩
  · simpa [Settlement.localFlow,Call.outgoing,dir,localAsset] using Settlement.locked_delta ok (r.key e.route)
  simpa [localAsset] using Settlement.inbound_exact ok dir

theorem decoded (ok : operation r e = some o) :
    o = expected r e ∧ recover (!e.outgoing) (kinds [o]) =
      some [site (!e.outgoing) (domestic r e)] := by
  cases dir : e.direction <;> by_cases home : r.homeDomain (r.key e.route) = 0 <;>
    simp [operation,dir,home] at ok
  all_goals
    try have ok := And.right ok
    subst o
    simp [expected,domestic,Call.outgoing,dir,home,kinds,AssetTrace.kind,recover]

def Exact (c : Manager n) (s z : State n) (e : Call n) (incoming : Bool) (ops : List (Op n)) :=
  let sites := [site incoming (domestic c.registry e)]
  incoming = !e.outgoing ∧ c.listing = false ∧ permitted c e ∧ 0 < e.amount ∧
  Settlement.settle c.registry c.controls (fun _ _ => true) s.cash e = some z.cash ∧
  operation c.registry e = some (expected c.registry e) ∧
  ops = [expected c.registry e] ∧ recover incoming (kinds ops) = some sites ∧
  Runs (method incoming).name (body incoming) sites

theorem posted (root : b.name = (method incoming).name) (ok : step d c s b = some z) :
    ∃ a actor e, Approved d b a ∧ a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Fields c d.resolve a.ticket actor (method incoming) (.relay e) ∧ Exact c s z e incoming b.ops := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp only [root,named,Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨op,plan,rest⟩ := Option.bind_eq_some_iff.mp rest
  have args := fields input
  obtain ⟨e,rfl,dir⟩ : ∃ e, i = .relay e ∧ incoming = !e.outgoing := by
    cases i with
    | register => cases incoming <;> contradiction
    | relay e =>
      refine ⟨e,rfl,?_⟩
      obtain ⟨_,_,_,dir⟩ := e
      cases incoming <;> cases dir <;> first | rfl | contradiction
  simp only [payment] at plan
  split at plan
  · rename_i permit
    split at rest
    · rename_i guard
      obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have result : Settlement.settle c.registry c.controls (fun _ _ => true) s.cash e =
          some (Settlement.record c.registry s.cash e l) := by
        change Ledger.step _ s.cash.ledger op = some l at paid
        rw [Settlement.settle,ite_eq_left permit.2.1,plan,Settlement.effect,paid]
        rfl
      obtain ⟨role,word⟩ := decoded plan
      refine ⟨a,actor,e,PostedHistory.lookup_iff.mp look,guard.1,guard.2.1,who,args,dir,
        permit.1,permit.2.2,(Settlement.route_guard result).2.2.2,result,?_,?_,?_,?_⟩
      · exact role ▸ plan
      · rw [guard.2.2,role]
      · rw [guard.2.2,dir]; exact word
      exact (paths ..).mpr (.inr ⟨_,rfl⟩)
    contradiction
  contradiction

theorem recovery {table : List Rule} {sites : Ticket → List Site}
    (root : b.name = (method incoming).name) (ok : step d c s b = some z)
    (generated : ∀ rule ∈ table, rule.entry.name = b.name → rule.body = body incoming)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    ∃ a e, Approved d b a ∧ Exact c s z e incoming b.ops ∧
      sites a.ticket = [site incoming (domestic c.registry e)] := by
  obtain ⟨a,_,e,approved,_,_,_,_,result⟩ := posted root ok
  refine ⟨a,e,approved,result,?_⟩
  obtain ⟨_,_,_,name,issued⟩ := approved
  obtain ⟨⟨rule,mem,key,run⟩,agree⟩ := AssetAlignment.checked pass issued
  rw [generated rule mem (key.trans name),key,name,root] at run
  obtain ⟨_,_,_,_,_,_,_,found,_⟩ := result
  exact Option.some.inj ((aligned run agree).symm.trans found)

end SoraSwap.BridgeBranches
