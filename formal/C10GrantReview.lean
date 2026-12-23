/- SPDX-License-Identifier: Apache-2.0 -/
import C10GrantLayout
import C10GrantWriter

/-! Verify the ordered host projections against the native executions.
The old caller-provided directory is discarded. The authentic history
and keyed evidence must describe this same deployment and execution. -/
namespace GrantReview
open SoraSwap
open GrantRecord (Env Tx Result Issued column)
open GrantWriter (Point Live)
open GrantSeries (Tracked)
open GrantBook (bind site)
open StateRoot (Bytes)
open KeyedWorld (World)
open QuantityCoverage (Authority Authentic)
open PurposeContract (Data)
open SignerTimeline (Population)
open Ledger (Op)
open CodeC10HostQueue (Input stamp)
open MultiSigner (Step Call ledger)
open EffectAudit (batches)
open SignerAudit (inputs)
open NativeProgram (Store)

variable {n : Nat} {pop : Population}

def table (jobs : List (Tx n)) := jobs.map column

def review (env : Env n) (c : Data pop n) (jobs : List (Tx n)) :=
  decide (env.network = c.pin.network) && GrantLayout.audit env c &&
  GrantBook.review c (table jobs) && LifeCoverage.review c env.clock

structure Verified (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (w v : Store)
    (auth : Authority) (first last : World) (actual : List Bytes) : Prop where
  network : env.network = c.pin.network
  layout : GrantLayout.audit env c = true
  checked : GrantBook.Verified c (table jobs) auth bundle first last actual
  lifecycle : LifeCoverage.Verified c env.clock
  history : Tracked env pop c.s w v c.xs jobs

structure Site (env : Env n) (c : Data pop n) (jobs : List (Tx n)) (i : Nat)
    (x : Call n) (left : List (Op n)) (o : Op n) (right : List (Op n))
    (h : Input n) (account : Bytes) (tx : Tx n) (s t : Store) (z : Result n) (p : Point n) : Prop where
  selected : (batches c.s (inputs c.xs))[i]? = some x
  address : jobs[i]? = some tx
  issued : Issued env tx s t z
  call : z.call = x
  ops : x.inv.ops = left ++ o :: right
  profile : tx.run.p = pop
  network : z.request.val.network = c.pin.network
  opening : tx.run.s = QuantityChain.advance c.s ((batches c.s (inputs c.xs)).take i)
  native : Live env tx s z left o right p
  physical : site p.event = site h.event
  stamp : p.effect.origin = CodeC10HostQueue.stamp h.origin
  bytes : GrantAddress.account p.leaf.address = account

variable {env : Env n} {c : Data pop n} {jobs : List (Tx n)}
  {w v : Store} {auth : Authority} {first last : World} {actual : List Bytes}
  {i : Nat} {x : Call n} {left right : List (Op n)} {o : Op n} {h : Input n}
  {account : Bytes} {is : List (Input n)} {l tail : List (Step pop n)}

theorem checked (approved : AssetAccess.approved bundle)
    (mapped : AssetTrace.Mapped bundle (MultiSigner.invocations c.xs))
    (backed : Ledger.Backed c.s) (native : Authentic auth c.e actual first last)
    (runs : Tracked env pop c.s w v c.xs jobs) (ok : review env c jobs = true) :
    Verified env c jobs w v auth first last actual := by
  simp only [review,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨net,layout⟩,book⟩,clock⟩ := ok
  exact ⟨net,layout,GrantBook.checked approved mapped backed native book,LifeCoverage.checked clock,runs⟩

theorem ignored (env : Env n) (c : Data pop n) (jobs : List (Tx n))
    (d : PurposeHost.Directory) :
    review env {c with directory := d} jobs = review env c jobs := by rfl

theorem executed (pass : Verified env c jobs w v auth first last actual)
    (selected : (batches c.s (inputs c.xs))[i]? = some x) (ops : x.inv.ops = left ++ o :: right)
    (atCall : c.hosts[i]? = some is) (atHost : is[left.length]? = some h)
    (source : PurposeHost.Bound (GrantBook.directory (table jobs)) h o account) :
    ∃ tx s t z p, Site env c jobs i x left o right h account tx s t z p := by
  obtain ⟨tx,s,t,z,idx,issued,call,profile,net,opening⟩ := GrantSeries.position pass.history selected
  obtain ⟨p,native⟩ := GrantWriter.locate issued (show z.call.inv.ops = left ++ o :: right by rw [call,ops])
  have hit : (table jobs)[i]? = some (column tx) := by rw [table,List.getElem?_map,idx]; rfl
  have equal := GrantBook.position pass.checked atCall atHost source hit
  have same := Option.some.inj (Option.some.inj (native.indexed.symm.trans equal))
  obtain ⟨place,origin,bytes⟩ := GrantBook.Claim.mk.inj same
  exact ⟨tx,s,t,z,p,selected,idx,issued,call,ops,profile,
    issued.receipt.network.signed.trans (net.trans pass.network),opening,native,place,origin,bytes⟩

theorem selected {t : Ledger.State n}
    (part : c.xs = l ++ .invoke x :: tail)
    (ran : Ledger.run x.inv.auth (ledger c.s l) x.inv.ops = some t)
    (ops : x.inv.ops = left ++ o :: right) (index : (batches c.s (inputs l)).length = i) :
    (batches c.s (inputs c.xs))[i]? = some x ∧
    (batches c.s (inputs c.xs)).take i = batches c.s (inputs l) := by
  subst i
  rw [QuantityChain.split part ran (by simp [ops]),List.take_left,
    List.getElem?_append_right (by omega),Nat.sub_self]
  exact ⟨rfl,rfl⟩

end GrantReview

open Lean in
run_elab do
  for name in #[
      `GrantReview.checked,
      `GrantReview.ignored,
      `GrantReview.executed,
      `GrantReview.selected] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
