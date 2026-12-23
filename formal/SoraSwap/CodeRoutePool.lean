/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRoutePrograms
import SoraSwap.SwapIntent

/-!
Link a directed venue to the router's decoded state and to a model of
the three pool calls. The pool model uses the indexed full-fill walk.
Matching the pool image to that model is a separate obligation.
-/
namespace SoraSwap.CodeRoutePool
open CodeQuoteEval (Inputs unitOf)
open CodeRouteEval (Allowed Answer input Receipt)
open CodeRoutePrograms (stage code expected response side)
open CodeRouteTable (Method Verified)
open CodeImage (File)
open SwapIntent (Venue Quote)
open SwapArithmetic.Projection (inputTick)

variable {n : Nat} {v : Venue n} {e : Inputs} {i : Fin n} {address : Nat}
  {a : Answer} {file : File} {m : Method} {x : Int} {d q limit paid used : Nat}

structure Snapshot (v : Venue n) (e : Inputs) (i : Fin n) (address : Nat) : Prop where
  caller : e.field 0 = i.val
  router : e.field 16 = v.router.val
  assets : ∀ b, input e b = v.asset b
  pool : e.field 18 = address

structure Ready (v : Venue n) (e : Inputs) : Prop where
  unpaused : e.field 12 = 0
  readable : e.readable v.input = true
  precision : unitOf e v.input = inputTick v.pool.cfg

def model (v : Venue n) (address : Nat) : Answer := fun pc desc receiver params =>
  if receiver = address then
    match pc,desc,params with
    | 1252,46,[amount,b,minimum,1] =>
      if b = code v.base then (SwapExecution.execute v.pool amount minimum true).map Prod.snd
      else none
    | 1597,50,[amount,minimum] =>
      if v.base then (SwapExecution.execute v.pool amount minimum true).map Prod.snd else none
    | 1704,52,[amount,minimum] =>
      if v.base then none else (SwapExecution.execute v.pool amount minimum true).map Prod.snd
    | _,_,_ => none
  else none

/-- Only these responses are required. The host is unrestricted at other calls. -/
def Child (v : Venue n) (address : Nat) (a : Answer) :=
  ∀ direct q limit,
    a (CodeRoutePrograms.pc direct v.base) (CodeRoutePrograms.descriptor direct v.base) address
      (CodeRoutePrograms.request direct v.base q limit) =
      (SwapExecution.execute v.pool q limit true).map Prod.snd

theorem model_child (v : Venue n) (address : Nat) : Child v address (model v address) := by
  intro direct amount minimum
  cases direct <;> cases h : v.base <;>
    simp [model,CodeRoutePrograms.pc,CodeRoutePrograms.descriptor,CodeRoutePrograms.request,
      CodeSwap.swap,CodeSwap.debit,h]

theorem accepted (snap : Snapshot v e i address) (ready : Ready v e)
    (ok : SwapExecution.execute v.pool q limit true = some (used,paid)) :
    Allowed e q (code v.base) ∧ used = q ∧ 0 < paid ∧ limit ≤ paid := by
  obtain ⟨aligned,_,_,pos,le,full,gt,min,_⟩ := SwapArithmetic.accepted ok
  refine ⟨⟨ready.unpaused,Nat.lt_of_lt_of_le pos le,?_,?_⟩,full rfl,gt,min⟩
  · cases v.base <;> decide
  · have b : decide (code v.base = 1) = v.base := by cases v.base <;> rfl
    rw [b,snap.assets]
    exact ⟨ready.readable,ready.precision.symm ▸ aligned⟩

theorem evaluated (ok : Verified file) (snap : Snapshot v e i address) (ready : Ready v e)
    (child : Child v address a) (direction : side m x = code v.base) :
    stage file e a d m q x limit =
      (SwapExecution.execute v.pool q limit true).map fun result =>
        expected e (decide (m = .direct)) v.base q limit result.2 := by
  have b : decide (code v.base = 1) = v.base := by cases v.base <;> rfl
  rw [CodeRoutePrograms.refinement ok,direction,CodeRoutePrograms.spec,b]
  have reply (direct : Bool) : response e a direct v.base q limit =
      (SwapExecution.execute v.pool q limit true).map Prod.snd := by
    unfold response
    rw [snap.pool,child]
  cases h : SwapExecution.execute v.pool q limit true with
  | none => simp [reply,h]
  | some result =>
    obtain ⟨u,p⟩ := result
    simp [(accepted snap ready h).1,reply,h]

theorem agreement (ok : Verified file) (snap : Snapshot v e i address) (ready : Ready v e)
    (child : Child v address a) (direction : side m x = code v.base)
    (direct : side .direct x = code v.base) :
    (stage file e a d .direct q x limit).map Receipt.result =
      (stage file e a d m q x limit).map Receipt.result := by
  rw [evaluated ok snap ready child direct,evaluated ok snap ready child direction]
  cases SwapExecution.execute v.pool q limit true <;> cases m <;> rfl

theorem completed (ok : Verified file) (snap : Snapshot v e i address) (ready : Ready v e)
    (child : Child v address a) (direction : side m x = code v.base)
    {r : Receipt} (done : stage file e a d m q x limit = some r) :
    SwapExecution.execute v.pool q limit true = some (q,r.result) ∧
    0 < r.result ∧ limit ≤ r.result ∧
    r = expected e (decide (m = .direct)) v.base q limit r.result := by
  rw [evaluated ok snap ready child direction] at done
  obtain ⟨⟨u,p⟩,exec,rfl⟩ := Option.map_eq_some_iff.mp done
  obtain ⟨_,full,gt,min⟩ := accepted snap ready exec
  subst u
  cases m <;> exact ⟨exec,gt,min,rfl⟩

end SoraSwap.CodeRoutePool
