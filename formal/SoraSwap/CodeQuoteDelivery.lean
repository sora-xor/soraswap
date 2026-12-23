/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteBinding
import SoraSwap.CodePublicFrame

/-!
A numeric result selected in the compiled caller has a corresponding
ledger operation for every positive amount. Under the publication
interface the complete observed frame is its canonical rendering.
-/
namespace SoraSwap.CodeQuoteDelivery
open CodePolicy (Loaded)
open CodeQuoteCalls (Slot Trace Issued)
open CodeQuotePlan (Request results plan)
open CodeQuoteBinding (card goal dep frame ticket Certified)
open CodePublicFrame (Names render)
open N3xExecution.Projection

variable {n : Nat}

def amount (slot : Slot) (out : List Nat) := out[slot.index]?.getD 0

def operation (c : Config n) (who : Fin n) (slot : Slot) (out : List Nat) : Ledger.Op n :=
  let h := c.hub
  let q := amount slot out
  match slot with
  | .minted => ⟨h.token,.mint who q⟩
  | .usdt => ⟨h.a,.transfer h.vault who q⟩
  | .usdc => ⟨h.b,.transfer h.vault who q⟩
  | .kusd => ⟨h.c,.transfer h.vault who q⟩

def extra (scope : String) : Slot → List String
  | .minted => []
  | _ => [scope]

/-- The ABI premise uses this interpretation of abstract return words.
    The selected dependency and the published quantity follow below. -/
def meaning (names : Names n) (c : Config n) (who : Fin n) (out : List Nat)
    (scope : String) (other : CodeResolved.Dependency → String) : CodeResolved.Dependency → String
  | .authority => names.account who
  | .scope => scope
  | .scalar "VaultAccount" .account => names.account c.hub.vault
  | .scalar "N3xAsset" .asset => names.asset c.hub.token
  | .scalar "UsdtAsset" .asset => names.asset c.hub.a
  | .scalar "UsdcAsset" .asset => names.asset c.hub.b
  | .scalar "KusdAsset" .asset => names.asset c.hub.c
  | .minted .. => AssetNumber.magnitude (out[0]?.getD 0)
  | .redeemed i _ => AssetNumber.magnitude (out[i]?.getD 0)
  | u => other u

variable {files : List Loaded} {x : Loaded} {slot : Slot} {c : Config n} {ctx : Context n}
  {s : Book} {sc : Nat → Option Nat} {t : CodeQuoteEval.Table} {d : Nat} {r : Request}
  {p : Plan n} {out : List Nat} {names : Names n} {scope : String}
  {other : CodeResolved.Dependency → String}

theorem positive {q : Nat} {a : Ledger.Asset} {i j : Fin n} (pos : 0 < q) :
    (⟨a,.transfer i j q⟩ : Ledger.Op n) ∈ N3xLedger.move a i j q := by
  simp [N3xLedger.move,pos]

theorem batch (accepted : CodeQuotePlan.consume c s ctx.actor r (ticket c s r) = some p)
    (same : r.order = slot.order) (pos : 0 < amount slot (ticket c s r)) :
    operation c ctx.actor slot (ticket c s r) ∈ p.ops := by
  cases r with
  | deposit a b z =>
    cases slot <;> try contradiction
    simp [ticket,CodeQuoteViews.deposit,CodeQuotePlan.consume] at accepted
    rw [← accepted.2]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  | burn q =>
    simp [ticket,CodeQuoteViews.burn,CodeQuotePlan.consume] at accepted
    rw [← accepted.2]
    cases slot <;> try contradiction
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inl (positive pos)))))
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr
        (.inr (positive pos)))))
    · exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr
        (positive pos)))

theorem packet (names : Names n) (c : Config n) (who : Fin n) (out : List Nat)
    (scope : String) (other : CodeResolved.Dependency → String) (slot : Slot) :
    ((card slot).op,some ((frame slot).map (meaning names c who out scope other))) =
      render names (operation c who slot out) (extra scope slot) := by
  cases slot <;> rfl

variable {α : Type} {a : CodeSelection.Algebra α} {host : CodePublish.Primitives α}
  {view : α → String}

/-- A conditional publication result. Reads relate symbolic memory to
    the host interpretation, including the return table. Traces start
    at the caller entry in the activation model. -/
theorem delivered (users : CodeUser.All files) (mem : x ∈ files) (ok : Certified x slot)
    (precision : CodeQuoteEval.Scales c sc) (same : r.order = slot.order)
    (accepted : plan x.file c ctx s sc t d r = some p)
    (output : results x.file c ctx s sc t d r = some out)
    (live : 0 < amount slot out)
    (write : CodeVisible.Execution x (card slot) slot.order.job (fun _ => true) (goal slot)
      a host view (meaning names c ctx.actor out scope other)) :
    out = ticket c s r ∧ out[slot.index]? = some (amount slot out) ∧
    operation c ctx.actor slot out ∈ p.ops ∧
    ((card slot).op,CodeDelivery.observe x.file (card slot) a host view) =
      render names (operation c ctx.actor slot out) (extra scope slot) ∧
    ∃ state history, Trace x.file slot.order.entry slot.pc state history ∧
      Issued x.file slot.order history ∧
      (CodeTrack.inspect slot.location).run state = some slot.word ∧
      CodeResolved.decode slot.order.job slot.word = some (dep slot) ∧
      CodeVisible.Reads x slot.order.job state a view (meaning names c ctx.actor out scope other) := by
  obtain ⟨got,used⟩ := CodeQuoteBinding.returned ok.programs precision accepted
  have eq := Option.some.inj (output.symm.trans got)
  subst out
  have index := ok.caller.index
  rw [← same,← (CodeQuoteBinding.width c s r).2] at index
  refine ⟨rfl,by simp [amount,index],batch used same live,?_,?_⟩
  · obtain ⟨_,deps,seen⟩ := CodeVisible.delivered users mem write
    have exactFrame := (CodeQuoteBinding.layout slot).2.2.2.2.1
    rw [exactFrame,Option.some.injEq] at deps
    rw [seen,← deps]
    exact packet ..
  · obtain ⟨state,path,reads⟩ := write.selection
    have profile : CodeRecipes.profile slot.order.job (fun _ => true) = [] := by cases slot <;> rfl
    rw [profile,(CodeQuoteBinding.layout slot).2.2.1] at path
    obtain ⟨log,trace,issued,_,word⟩ := ok.caller.run path
    exact ⟨state,log,trace,issued,word,(CodeQuoteBinding.layout slot).2.2.2.1,reads⟩

end SoraSwap.CodeQuoteDelivery
