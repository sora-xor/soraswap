/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeReceipt
import SoraSwap.Privacy

/-!
The observer sees the symbolic trace, concrete publications, proposed
payments and return value, including error paths. Only the presence of a
prior listing or outbound transfer is retained, never its contents.
Disclosure of final admission is treated separately.
-/
namespace SoraSwap.CodeBridgePrivacy
open CodeBridgeReceipt (Receipt resolve values report observe expected success)
open CodeBridgeSelect (Encoding select stored outbound inbound)
open CodeBridgeDeterminism (path frame)
open CodeBridgeSpec (spec)
open CodePolicy (Loaded)
open BridgePosted (Manager State Action)

variable {n : Nat}

def reset (n : Nat) : State n :=
  ⟨⟨⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩,fun _ => 0,fun _ => 1,fun _ => none,
    fun _ => false⟩,fun _ => none⟩

def mask (c : Manager n) (s : State n) (a : Fin n) : Action n → State n
  | .register k .. =>
    {reset n with entries := fun _ => (s.entries k).map (fun _ => ⟨0,a,0,0,0⟩)}
  | .relay e =>
    let k := c.registry.key e.route
    let clean := (reset n).cash
    match e.direction with
    | .send .. =>
      {reset n with cash := {clean with
        locked := fun _ => s.cash.locked k
        nextNonce := fun _ => s.cash.nextNonce e.route
        outbound := fun _ => (s.cash.outbound e.id).map (fun _ => ⟨0,a,0,0,0⟩)}}
    | .receive .. =>
      {reset n with cash := {clean with
        locked := fun _ => s.cash.locked k
        consumed := fun _ => s.cash.consumed e.id}}

def projected (z : Encoding) (c : Manager n) (s : State n) (a : Fin n)
    (op : Action n) : Option (Receipt n) := do
  let r := spec (path z c s a op)
  let items ← (values r).mapM (resolve c (frame c a op))
  return ⟨r,items,expected c s a op⟩

theorem reads (z : Encoding) (c : Manager n) (s : State n) (a : Fin n)
    (op : Action n) :
    path z c (mask c s a op) a op = path z c s a op ∧
    expected c (mask c s a op) a op = expected c s a op := by
  cases op with
  | register k coin h d =>
    cases hit : s.entries k <;>
      simp [mask,path,expected,CodeBridgeSelect.listing,CodeBridgeListing.allowed,
        CodeBridgeApproval.registration,BridgePosted.State.book,hit]
  | relay e =>
    obtain ⟨i,j,q,dir⟩ := e
    cases dir <;>
      simp only [path,mask,select,CodeBridgeSelect.opening,stored,outbound,inbound,expected,
        Settlement.permitted,CodeBridgePlan.result,Settlement.Call.outgoing] <;>
      first | exact ⟨rfl,rfl⟩ | simp

variable {x : Loaded} {c : Manager n} {z : Encoding} {s : State n} {a : Fin n}
  {op : Action n}

theorem disclosure (ok : CodeBridgeImage.Checked x) :
    report x.file z c s a op = projected z c (mask c s a op) a op := by
  obtain ⟨chosen,proposed⟩ := reads z c s a op
  rw [projected,chosen,proposed]
  obtain ⟨_,read,result⟩ := CodeBridgeReceipt.captured (z := z) (c := c) (s := s) (a := a) (op := op) ok
  simp [read,result]

theorem independent (ok : CodeBridgeImage.Checked x) (a : Fin n)
    (op : Action n) (z : Encoding) (c : Manager n) (states : Privacy.Secrets → State n)
    (same : ∀ i j, mask c (states i) a op = mask c (states j) a op) :
    ∀ i j, report x.file z c (states i) a op = report x.file z c (states j) a op := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

theorem admission {t : State n} {grant other : Ledger.Admit n}
    (ok : CodeBridgeImage.Checked x)
    (same : mask c s a op = mask c t a op) :
    observe x.file z c grant s a op = observe x.file z c other t a op ↔
      success x.file z c grant s a op =
        success x.file z c other t a op := by
  simp only [observe,disclosure ok,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeBridgePrivacy
