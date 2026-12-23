/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetReplay
import SoraSwap.AssetPathComplete
import SoraSwap.FundingPeak
import SoraSwap.FundingTransfers

/-!
Use the certified source inventory to transfer the funding decision to
all attempts. Compute the opening requirement of the committed history
separately. Failed calls contribute no operations to that calculation.
-/
namespace SoraSwap.FundingHistory
open Ledger (State Op)
open AssetTrace (Invocation Mapped execute Attributed kind)
open AssetAccess (Entry approved)
open AssetPath (Rule Certified policy)
open AssetHistory (Journal journal)
open FundingLedger (Cell amount change required Funded book)
open FundingAdmission (post accept permits)
open FundingPlan (total close)

variable {n : Nat} {s t : State n} {entries : List Entry} {table : List Rule}
  {x : Invocation n} {xs : List (Invocation n)} {c : Cell n}

def delegated : List String :=
  ["dlmm.dlmm_router.route_swap", "dlmm.dlmm_router.route_exact_in_base",
   "dlmm.dlmm_router.route_exact_in_quote", "dlmm_hooks.hook_manager.native_twamm_tick",
   "launchpad.liquidity_executor.seed_liquidity", "launchpad.sale_factory.seed_liquidity",
   "launchpad.sale_factory.finalize_sale_activation"]

theorem stable (root : String) (mem : root ∈ delegated) : policy root = none := by
  have all : delegated.all (fun name => (policy name).isNone) = true := by decide +kernel
  exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp all _ mem)

theorem transfers (cert : Certified entries table) (mapped : Mapped entries xs)
    (mem : x ∈ xs) (fixed : policy x.entry.name = none) :
    ∀ o ∈ x.ops, ∃ i j q, o.action = .transfer i j q := by
  obtain ⟨known,access⟩ := mapped x mem
  rw [← cert.inventory,List.mem_map] at known
  obtain ⟨r,inside,same⟩ := known
  obtain ⟨alphabet,_,_,order⟩ := Rule.checked (List.all_eq_true.mp cert.checks _ inside)
  rw [Rule.order,same,fixed] at order
  intro o hit
  have mark := access o hit
  rw [← same] at mark
  have eq := eq_of_beq (List.all_eq_true.mp order _ ((alphabet _).mp mark))
  cases h : o.action <;> simp [h,kind] at eq
  exact ⟨_,_,_,rfl⟩

structure Posted (s t : State n) (ops : List (Op n)) : Prop where
  funded : Funded s ops
  closing : t = book s ops
  each : ∀ c, FundingPlan.Prefixes (change c) (amount s c) ops
  balances : ∀ c, amount t c + FundingPlan.paid (change c) ops =
    amount s c + FundingPlan.received (change c) ops
  endpoints : ∀ c, amount t c = amount s c - required ops c + (total (change c) ops).left

theorem posted {ops : List (Op n)} {auth : Ledger.Admit n} (ok : Ledger.run auth s ops = some t) :
    Posted s t ops := by
  obtain ⟨funded,_,rfl⟩ := FundingAdmission.run_iff.mp ok
  exact ⟨funded,rfl,FundingLedger.prefixes.mp funded,FundingLedger.equation funded,
    fun c => FundingLedger.result s ops c⟩

structure Attempt (s : State n) (x : Invocation n) : Prop where
  decision : ∀ t, Ledger.run x.auth s x.ops = some t ↔
    FundingLedger.check s x.ops = true ∧ permits x.auth s x.ops = true ∧ t = book s x.ops
  success : ∀ t, Ledger.run x.auth s x.ops = some t → Posted s t x.ops
  atomic : Ledger.commit x.auth s x.ops = post x.auth s x.ops
  refused : ¬ Funded s x.ops → Ledger.run x.auth s x.ops = none ∧ Ledger.commit x.auth s x.ops = s
  supply : policy x.entry.name = none ∨ x.entry.name ∈ delegated →
    (Ledger.commit x.auth s x.ops).supply = s.supply ∧
    (Ledger.commit x.auth s x.ops).policy = s.policy

theorem attempt (cert : Certified entries table) (mapped : Mapped entries xs)
    (mem : x ∈ xs) (s : State n) : Attempt s x := by
  refine ⟨fun t => by rw [FundingAdmission.decision,accept,Bool.and_eq_true,and_assoc],
    fun _ ok => posted ok,FundingAdmission.atomic ..,FundingAdmission.denied,?_⟩
  intro guard
  have only := transfers cert mapped mem (guard.elim id (stable _))
  obtain ⟨issued,stock⟩ := FundingTransfers.transfer_only only s
  rw [FundingAdmission.atomic,post]
  split
  · exact ⟨stock,issued⟩
  · exact ⟨rfl,rfl⟩

def ops (s : State n) (xs : List (Invocation n)) := (journal s xs).map Prod.snd

def Peak (entries : List Entry) (s : State n) (xs : List (Invocation n)) (c : Cell n)
    (l : Journal n) (e : Entry) (o : Op n) (r : Journal n) :=
  journal s xs = l ++ (e,o) :: r ∧ Attributed entries e o ∧
  FundingPeak.Peak (change c) (ops s xs) (l.map Prod.snd) o (r.map Prod.snd)

theorem peak (pass : approved entries) (mapped : Mapped entries xs)
    (positive : 0 < required (ops s xs) c) : ∃ l e o r, Peak entries s xs c l e o r := by
  obtain ⟨left,o,right,whereAt⟩ := FundingPeak.peak positive
  obtain ⟨l,rest,split,rfl,last⟩ := List.map_eq_append_iff.mp whereAt.miss.cut
  obtain ⟨⟨e,k⟩,r,rfl,eq,rfl⟩ := List.map_eq_cons_iff.mp last
  change k = o at eq
  subst k
  have mem : (e,o) ∈ journal s xs := by rw [split]; simp
  exact ⟨l,e,o,r,split,(AssetHistory.recorded pass mapped mem).1,whereAt⟩

theorem unique {l u r v : Journal n} {e f : Entry} {o b : Op n}
    (one : Peak entries s xs c l e o r) (two : Peak entries s xs c u f b v) :
    l = u ∧ e = f ∧ o = b ∧ r = v := by
  obtain ⟨eq,_,_⟩ := FundingPeak.unique one.2.2.miss two.2.2.miss
  have size : l.length = u.length := by simpa using congrArg List.length eq
  have cut := one.1.symm.trans two.1
  have same := congrArg (List.take l.length) cut
  rw [List.take_left,size,List.take_left] at same
  subst u
  cases List.append_cancel_left cut
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Report (entries : List Entry) (s : State n) (xs : List (Invocation n)) : Prop where
  allCalls : ∀ l x r, xs = l ++ x :: r → Attempt (execute s l) x
  total : Posted s (execute s xs) (ops s xs)
  peak : ∀ c, 0 < required (ops s xs) c → ∃ l e o r, Peak entries s xs c l e o r

def Checked (entries : List Entry) :=
  ∀ {n : Nat} (s : State n) (xs : List (Invocation n)), Mapped entries xs → Report entries s xs

theorem verified (pass : approved entries) (cert : Certified entries table) : Checked entries := by
  intro n s xs mapped
  exact ⟨fun l x r cut => attempt cert mapped (by rw [cut]; simp) _,
    posted (AssetReplay.reconstruct s xs),fun c => peak pass mapped⟩

end SoraSwap.FundingHistory
