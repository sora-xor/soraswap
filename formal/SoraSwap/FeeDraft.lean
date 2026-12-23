/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeFunding

/-! Nonexempt authority quotes. Recompute the frame, charges and
funding for each candidate. The successful result requires a second,
strict evaluation on that very candidate. No convergence assumption. -/
namespace SoraSwap.FeeDraft

open SigningFiles (Bytes)
open ManifestFees (Charge Intent Canonical)
open FeeLimits (Bill allowed find row)
open FeeSchedule (Meter Rates gas max64 nexus pipeline)
open FeeLedger (Layout)
open FeeFunding (Reserve)
open Ledger (State)

variable {n : Nat}

structure Host (n : Nat) where
  measure : Intent → Option Meter
  rates : Rates
  currency : Bytes
  assets : List Bytes
  rate : Bytes → Option Nat
  layout : Bill → Layout n
  state : State n
  reserved : Reserve n

def components (b : Bill) :=
  row .nexus b.nexusAsset b.nexusAmount ++ row .pipelineGas b.gasAsset b.gasAmount

def select (strict : Bool) (assets : List Bytes) (i : Intent) :=
  match find i.limits .pipelineGas with
  | some x => if assets.contains x.asset then some x.asset else if strict then none else assets.head?
  | none => if strict then none else assets.head?

def gasQuote (h : Host n) (m : Meter) (strict : Bool) (i : Intent) : Option (Bytes × Nat) := do
  if !h.assets.isEmpty && h.rates.perGas.m == 0 && gas m > 0 then
    let a ← select strict h.assets i
    let r ← h.rate a
    if 0 < r ∧ r ≤ max64 then return (a,pipeline m r) else none
  else return ([],0)

def evaluate (h : Host n) (strict : Bool) (i : Intent) : Option Bill := do
  if i.sponsor.isSome then none else
  let m ← h.measure i
  let q ← nexus h.rates m
  let g ← gasQuote h m strict i
  let b := Bill.mk g.1 g.2 h.currency q
  if strict && !allowed i.limits b then none else
  if FeeFunding.check (h.layout b) h.state h.reserved (components b) then some b else none

def recommend (i : Intent) (b : Bill) := {i with limits := components b}

def loop (h : Host n) : Nat → Intent → Option (Intent × Bill)
  | 0, _ => none
  | fuel + 1, i => do
    let b ← evaluate h false i
    let next := recommend i b
    if i = next then
      return (i,← evaluate h true i)
    else loop h fuel next

def quote (h : Host n) (i : Intent) := loop h 32 i

variable {h : Host n} {m : Meter} {i j : Intent} {b : Bill} {fuel : Nat}

theorem ordered (b : Bill) : Canonical (components b) := by
  unfold components row
  split <;> split <;> simp [Canonical] <;> omega

theorem strict_asset {xs : List Bytes} {a : Bytes} (ok : select true xs i = some a) :
    select false xs i = some a ∧ a ∈ xs ∧
    ∃ c, find i.limits .pipelineGas = some c ∧ c.asset = a := by
  unfold select at *
  cases f : find i.limits .pipelineGas <;> simp [f] at ok ⊢ <;> grind

theorem strict_gas {g : Bytes × Nat} (ok : gasQuote h m true i = some g) :
    gasQuote h m false i = some g := by
  unfold gasQuote at *
  split at ok
  · rename_i e
    obtain ⟨a,sel,t⟩ := Option.bind_eq_some_iff.mp ok
    rw [ite_eq_left e,(strict_asset sel).1]
    exact t
  · rename_i e
    rw [ite_eq_right e]
    exact ok

structure Validated (h : Host n) (i : Intent) (b : Bill) : Prop where
  authority : i.sponsor = none
  relaxed : evaluate h false i = some b
  limits : allowed i.limits b = true
  funding : FeeFunding.check (h.layout b) h.state h.reserved (components b) = true
  priced : ∃ m, h.measure i = some m ∧ nexus h.rates m = some b.nexusAmount ∧
    b.nexusAsset = h.currency ∧ gasQuote h m true i = some (b.gasAsset,b.gasAmount)

theorem validated (ok : evaluate h true i = some b) : Validated h i b := by
  unfold evaluate at ok
  split at ok
  · contradiction
  rename_i payer
  obtain ⟨m,got,t⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q,root,u⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨⟨a,g⟩,paid,w⟩ := Option.bind_eq_some_iff.mp u
  dsimp only at w
  split at w
  · contradiction
  rename_i le
  split at w
  · rename_i funded
    cases w
    refine ⟨by simpa using payer,?_,by simpa using le,funded,⟨m,got,root,rfl,paid⟩⟩
    simp [evaluate,payer,got,root,strict_gas paid,funded]
  · contradiction

theorem fixed (ok : loop h fuel i = some (j,b)) :
    j.sponsor = i.sponsor ∧ j.gas = i.gas ∧ j.limits = components b ∧
    evaluate h true j = some b := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [loop] at ok
    obtain ⟨v,trial,t⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at t
    split at t
    · rename_i eq
      obtain ⟨w,yes,back⟩ := Option.bind_eq_some_iff.mp t
      cases back
      have same := Option.some.inj (trial.symm.trans (validated yes).relaxed)
      subst v
      exact ⟨rfl,rfl,congrArg Intent.limits eq,yes⟩
    · exact ih (i := recommend i v) t

theorem confirmed (ok : quote h i = some (j,b)) :
    i.sponsor = none ∧ j.gas = i.gas ∧ j.limits = components b ∧
    Canonical j.limits ∧ Validated h j b := by
  obtain ⟨sponsor,g,ls,yes⟩ := fixed ok
  have done := validated yes
  exact ⟨sponsor.symm.trans done.authority,g,ls,ls.symm ▸ ordered b,done⟩

theorem reserve {live : Bill} {t : State n} {auth : Ledger.Admit n} {a : Bytes} {w : Fin n}
    (ok : quote h i = some (j,b)) (pass : allowed j.limits live = true)
    (run : Ledger.run auth h.state (FeeLedger.ops (h.layout b) none live) = some t)
    (used : 0 < FeeLedger.paid (h.layout b) none live a w) :
    h.reserved a w ≤ t.balance ((h.layout b).index a) w := by
  obtain ⟨_,_,ls,canon,valid⟩ := confirmed ok
  rw [ls] at canon pass
  exact FeeFunding.retained canon pass valid.funding run used

end SoraSwap.FeeDraft
