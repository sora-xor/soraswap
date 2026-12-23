/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedSeries

/-!
Attribute a successful nonempty invocation to a browser send. Invocation
positions count every step, and send positions count only observations.
The same request may be sent more than once. A fixed send position can
support only one committed invocation, even across signer profiles.
-/
namespace SoraSwap.PrivateReplay

open BrowserSubmission (Delivery)
open Ledger (State)
open MultiSigner (Step Call ledger events)
open PostedHistory (batch posted)
open SharedSafety (Released)
open SharedSeries (Protected ledger_append)
open SignerTimeline (Population)

variable {n : Nat} {p : Population}

/-- Include every matching release in the full history. The uniqueness
    result does not require a particular choice of the earliest source. -/
def FromRead (s : State n) (steps : List (Step p n)) (callIndex i : Nat) : Prop :=
  ∃ l x r t k req j, ∃ delivery : Delivery (p.context j),
    steps = l ++ .invoke x :: r ∧ l.length = callIndex ∧
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ [] ∧
    x.tag = some (k,req) ∧ Released p k req j delivery ∧
    (events steps)[i]? = some (.send j (.browser delivery))

variable {s t u : State n} {steps l r left right : List (Step p n)}
  {x y : Call n} {a b i : Nat}

theorem earlier (safe : Protected s steps) (split : steps = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    ∃ i, i < (events l).length ∧ FromRead s steps l.length i := by
  obtain ⟨k,req,tag,⟨d,hit,sent⟩,_⟩ := safe _ _ _ _ split ran active
  obtain ⟨pos,lt,eq⟩ := List.mem_iff_getElem.mp hit
  refine ⟨pos,lt,l,x,r,t,k,req,k,d,split,rfl,ran,active,tag,sent,?_⟩
  have whole : events steps = events l ++ events r := by rw [split]; simp [events]
  rw [whole,List.getElem?_append_left lt,List.getElem?_eq_getElem lt,eq]

/-- Starting the suffix from the first call's actual committed state
    preserves the later call's successful execution and posting. -/
private theorem later (first : steps = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (second : steps = left ++ .invoke y :: right)
    (done : Ledger.run y.inv.auth (ledger s left) y.inv.ops = some u)
    (active : y.inv.ops ≠ []) (lt : l.length < left.length) :
    batch y ∈ posted t r := by
  rcases List.append_eq_append_iff.mp (first.symm.trans second) with
    ⟨middle,pre,rest⟩ | ⟨more,pre,_⟩
  · cases middle with
    | nil => simp [pre] at lt
    | cons head middle =>
      rw [List.cons_append,List.cons.injEq] at rest
      obtain ⟨rfl,tail⟩ := rest
      rw [pre,ledger_append] at done
      change Ledger.run y.inv.auth
        (ledger (Ledger.commit x.inv.auth (ledger s l) x.inv.ops) middle) y.inv.ops = some u at done
      rw [Ledger.commit,ran,Option.getD_some] at done
      rw [PostedHistory.occurrence tail done active]
      simp
  · rw [pre,List.length_append] at lt
    omega

private theorem no_later (safe : Protected s steps)
    (first : FromRead s steps a i) (second : FromRead s steps b i) : ¬ a < b := by
  intro lt
  obtain ⟨l,x,r,t,k,req,j,d,split,rfl,ran,active,tag,send,hit⟩ := first
  obtain ⟨l',y,r',u,h,q,j',d',split',rfl,done,active',tag',send',hit'⟩ := second
  have same := Option.some.inj (hit.symm.trans hit')
  cases same
  obtain ⟨_,_,actual,_,secure⟩ := safe _ _ _ _ split ran active
  rw [tag] at actual
  cases actual
  have mem := later split ran split' done active' lt
  have key := send'.2.1.symm.trans send.2.1
  have request := send'.2.2.1.trans send.2.2.1.symm
  exact (secure.unused _ mem h q.val (by simp [batch,tag']) key).1 request

theorem unique (safe : Protected s steps)
    (first : FromRead s steps a i) (second : FromRead s steps b i) : a = b := by
  exact Nat.le_antisymm (Nat.le_of_not_gt (no_later safe second first))
    (Nat.le_of_not_gt (no_later safe first second))

end SoraSwap.PrivateReplay
