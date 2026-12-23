/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedSafety

/-!
Aggregate principal debits across all profiles using a verification key.
The whitelist and per-request limits are supplied independently. Repeating
a request in the list does not increase the budget. Debits are summed before
credits, even if the same account receives money in the same invocation.
-/
namespace SoraSwap.SharedBudget
open Ledger (Asset State Op)
open MultiSigner (Step Directory ledger invocations)
open PostedHistory (Batch posted batch)
open SharedCheck (Keys request)
open SigningBoundary (Seed)
open CanonicalRequest (Request)
open EffectAudit (Permits)
open SignerTimeline (Population)

variable {n : Nat} {p : Population} {pk : Keys} {key : Seed} {a : Asset} {i : Fin n}
  {bs : List (Batch n)} {b : Batch n} {book : List Request} {limit : Request → Nat}
  {s : State n} {xs : List (Step p n)} {allow : Permits n} {users : Directory}

def gross (a : Asset) (i : Fin n) (ops : List (Op n)) :=
  (ops.map fun o => if o.asset = a then Ledger.debit i o.action else 0).sum

def selected (pk : Keys) (key : Seed) (b : Batch n) :=
  (request pk b).any fun pair => decide (pair.1 = key)

def debit (pk : Keys) (key : Seed) (a : Asset) (i : Fin n) (bs : List (Batch n)) :=
  (bs.map fun b => if selected pk key b then gross a i b.ops else 0).sum

def cap (book : List Request) (limit : Request → Nat) := (book.eraseDups.map limit).sum

/-- A request may be permitted at multiple indices and the operations
    may even differ. All positive charges must meet one common limit. -/
def Funded (pk : Keys) (key : Seed) (a : Asset) (i : Fin n)
    (allow : Permits n) (book : List Request) (limit : Request → Nat) : Prop :=
  ∀ k q ops, pk k = key → allow k q = some ops → 0 < gross a i ops →
    q ∈ book ∧ gross a i ops ≤ limit q

def Within (pk : Keys) (key : Seed) (a : Asset) (i : Fin n)
    (book : List Request) (limit : Request → Nat) (bs : List (Batch n)) : Prop :=
  ∀ b ∈ bs, ∀ q, request pk b = some (key,q) → 0 < gross a i b.ops →
    q ∈ book ∧ gross a i b.ops ≤ limit q

private theorem sum_bound (unique : (bs.map (request pk)).Nodup)
    (within : Within pk key a i book limit bs) :
    debit pk key a i bs ≤ (book.map limit).sum := by
  induction bs generalizing book with
  | nil => exact Nat.zero_le _
  | cons b rest ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    have tail : Within pk key a i book limit rest :=
      fun x h => within x (List.mem_cons_of_mem _ h)
    have less := ih unique.2 tail
    simp only [debit,List.map_cons,List.sum_cons] at less ⊢
    by_cases charged : selected pk key b = true ∧ 0 < gross a i b.ops
    · obtain ⟨hit,pos⟩ := charged
      rw [ite_eq_left hit]
      obtain ⟨q,tag⟩ : ∃ q, request pk b = some (key,q) := by
        cases read : request pk b with
        | none => simp [selected,read] at hit
        | some pair =>
          obtain ⟨who,q⟩ := pair
          have same : who = key := by simpa [selected,read] using hit
          exact ⟨q,by rw [same]⟩
      obtain ⟨member,le⟩ := within b List.mem_cons_self q tag pos
      obtain ⟨l,r,split⟩ := List.append_of_mem member
      have reduced : Within pk key a i (l ++ r) limit rest := by
        intro x h req other positive
        obtain ⟨known,fits⟩ := tail x h req other positive
        have distinct : req ≠ q := by
          rintro rfl
          exact unique.1 (List.mem_map.mpr ⟨x,h,other.trans tag.symm⟩)
        rw [split,List.mem_append,List.mem_cons] at known
        exact ⟨List.mem_append.mpr (known.imp_right (fun d => d.resolve_left distinct)),fits⟩
      have remain := ih unique.2 reduced
      rw [split]
      simp only [debit,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at remain ⊢
      omega
    · have zero : (if selected pk key b then gross a i b.ops else 0) = 0 := by
        split
        · rename_i yes
          exact Nat.eq_zero_of_not_pos (fun pos => charged ⟨yes,pos⟩)
        · rfl
      rw [zero,Nat.zero_add]
      exact less

theorem capped (unique : (bs.map (request pk)).Nodup)
    (within : Within pk key a i book limit bs) :
    debit pk key a i bs ≤ cap book limit := by
  apply sum_bound unique
  intro b h q tag positive
  obtain ⟨mem,le⟩ := within b h q tag positive
  exact ⟨List.mem_eraseDups.mpr mem,le⟩

open AssetPermit (Approval compile permits)
variable {network : CanonicalRequest.Bytes} {sigs : List AssetABI.Signature}
  {ρ : AssetInstruction.Resolution n} {approvals : List (Approval n)}

/-- Check successful instruction compilations on the selected credential.
    Unreadable or ambiguous permits still cannot authorize an invocation.
    This calculation is independent of the observed ledger and calls. -/
def check (pk : Keys) (key : Seed) (a : Asset) (i : Fin n)
    (book : List Request) (limit : Request → Nat)
    (network : CanonicalRequest.Bytes) (users : Directory) (sigs : List AssetABI.Signature)
    (ρ : AssetInstruction.Resolution n) (approvals : List (Approval n)) : Bool :=
  approvals.all fun entry =>
    if pk entry.ticket.key = key then
      match compile network users sigs ρ entry with
      | none => true
      | some ops =>
        let amount := gross a i ops
        decide (amount = 0 ∨ entry.ticket.request ∈ book ∧ amount ≤ limit entry.ticket.request)
    else true

theorem check_iff :
    check pk key a i book limit network users sigs ρ approvals = true ↔
      ∀ entry ∈ approvals, pk entry.ticket.key = key →
        ∀ ops, compile network users sigs ρ entry = some ops → 0 < gross a i ops →
          entry.ticket.request ∈ book ∧ gross a i ops ≤ limit entry.ticket.request := by
  rw [check,List.all_eq_true]
  constructor
  · intro pass entry mem same ops ok pos
    simpa [same,ok,Nat.ne_of_gt pos] using pass entry mem
  · intro allowed entry mem
    by_cases same : pk entry.ticket.key = key
    · cases ok : compile network users sigs ρ entry with
      | none => simp [same]
      | some ops =>
        by_cases zero : gross a i ops = 0
        · simp [same,zero]
        · simp [same,zero,allowed entry mem same ops ok (Nat.pos_of_ne_zero zero)]
    · simp [same]

theorem funded (pass : check pk key a i book limit network users sigs ρ approvals = true)
    (subset : ∀ k q ops, allow k q = some ops → permits network users sigs ρ approvals k q = some ops) :
    Funded pk key a i allow book limit := by
  intro k q ops same yes pos
  obtain ⟨entry,h⟩ := AssetPermit.permits_iff.mp (subset k q ops yes)
  obtain ⟨mem,id,req⟩ := h.record
  rw [← req]
  exact check_iff.mp pass entry mem ((congrArg pk id).trans same) ops
    (AssetPermit.compile_iff.mpr ⟨h.valid,h.issued⟩) pos

theorem within (ok : EffectAudit.accept users s xs allow = true)
    (paid : Funded p.verification key a i allow book limit) :
    Within p.verification key a i book limit (posted s xs) := by
  intro b seen q tagged pos
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp seen
  unfold EffectAudit.accept EffectAudit.replay at ok
  have permitted := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 x member
  cases tag : x.tag with
  | none => simp [batch,request,tag] at tagged
  | some pair =>
    obtain ⟨k,r⟩ := pair
    obtain ⟨who,req⟩ : p.verification k = key ∧ r.val = q := by
      simpa [batch,request,tag] using tagged
    simp only [EffectAudit.permitted,tag,Bool.and_eq_true,decide_eq_true_eq] at permitted
    subst q
    exact paid k r.val x.inv.ops who permitted.2 pos

/-- Every prefix uses only distinct requests from a single budget shared
    by all aliases. No assumptions on honest signature generation enter
    the arithmetic bound. -/
theorem bound (ok : SharedSafety.accept users s xs allow = true)
    (funded : Funded p.verification key a i allow book limit) :
    ∀ l r, xs = l ++ r → debit p.verification key a i (posted s l) ≤ cap book limit := by
  intro l r split
  subst xs
  obtain ⟨aliasGuard,approved⟩ := Bool.and_eq_true_iff.mp ok
  exact capped (SharedCheck.check_iff.mp (SharedCheck.split aliasGuard).1).requests
    (within (EffectAudit.accept_prefix approved) funded)

def outside (pk : Keys) (key : Seed) (a : Asset) (i : Fin n) (bs : List (Batch n)) :=
  (bs.map fun b => if selected pk key b then 0 else gross a i b.ops).sum

private theorem partition (pk : Keys) (key : Seed) (a : Asset) (i : Fin n) (bs : List (Batch n)) :
    debit pk key a i bs + outside pk key a i bs = (bs.map fun b => gross a i b.ops).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [debit,outside,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

theorem total (s : State n) (xs : List (Step p n)) (a : Asset) (i : Fin n) :
    ((posted s xs).map fun b => gross a i b.ops).sum =
      AssetHistory.total a (Ledger.debit i) (AssetHistory.journal s (invocations xs)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change (((EffectAudit.batches s (.invoke x :: SignerAudit.inputs rest)).map batch).map _).sum =
        AssetHistory.total _ _ (AssetHistory.journal s (x.inv :: invocations rest))
      rw [EffectAudit.batches,AssetHistory.journal]
      cases ran : Ledger.run x.inv.auth s x.inv.ops with
      | none => exact ih s
      | some t =>
        by_cases empty : x.inv.ops = []
        · simp only [empty,List.isEmpty_nil,ite_true,List.map_nil,List.nil_append]
          exact ih t
        · simp only [List.isEmpty_iff,empty,ite_false,List.map_cons,List.sum_cons]
          rw [show ((EffectAudit.batches t (SignerAudit.inputs rest)).map batch) = posted t rest from rfl,
            ih]
          simp [gross,batch,AssetHistory.total,List.sum_append,Function.comp_def]

/-- Outside transfers are not charged to the selected key. No positive
    debit disappears, including a burn, a self-transfer or an outgoing
    payment that is later refunded. -/
theorem balance (pk : Keys) (key : Seed) (a : Asset) (i : Fin n)
    (s : State n) (xs : List (Step p n)) :
    (ledger s xs).balance a i + debit pk key a i (posted s xs) + outside pk key a i (posted s xs) =
      s.balance a i + AssetHistory.total a (Ledger.credit i) (AssetHistory.journal s (invocations xs)) := by
  rw [Nat.add_assoc,partition,total]
  exact (AssetHistory.history s (invocations xs) a).wallets i

theorem loss (ok : SharedSafety.accept users s xs allow = true)
    (funded : Funded p.verification key a i allow book limit) :
    ∀ l r, xs = l ++ r →
      s.balance a i + AssetHistory.total a (Ledger.credit i) (AssetHistory.journal s (invocations l)) ≤
        (ledger s l).balance a i + cap book limit + outside p.verification key a i (posted s l) := by
  intro l r split
  rw [← balance p.verification key]
  exact Nat.add_le_add_right (Nat.add_le_add_left (bound ok funded l r split) _) _

theorem distinct (book : List Request) : book.eraseDups.Nodup := by
  cases book with
  | nil => simp
  | cons q rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by book.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem sum_le (limit : Request → Nat) {l r : List Request} (unique : l.Nodup)
    (subset : l ⊆ r) : (l.map limit).sum ≤ (r.map limit).sum := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons q rest ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (subset List.mem_cons_self)
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
    have sub : rest ⊆ left ++ right := by
      intro u mem
      have hit := subset (List.mem_cons_of_mem _ mem)
      rw [List.mem_append,List.mem_cons] at hit
      have diff : u ≠ q := by rintro rfl; contradiction
      exact List.mem_append.mpr (hit.imp_right fun h => h.resolve_left diff)
    have le := ih nd sub
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at le ⊢
    omega

theorem monotone (limit : Request → Nat) {l r : List Request} (subset : l ⊆ r) :
    cap l limit ≤ cap r limit := by
  apply sum_le limit (distinct l)
  exact fun _ mem => List.mem_eraseDups.mpr (subset (List.mem_eraseDups.mp mem))

/-- Combining per-profile request lists in any order or with any
    multiplicity does not alter the capacity of their union. -/
theorem same_cap (limit : Request → Nat) {l r : List Request} (same : ∀ q, q ∈ l ↔ q ∈ r) :
    cap l limit = cap r limit := by
  exact Nat.le_antisymm (monotone limit fun q => (same q).mp) (monotone limit fun q => (same q).mpr)

end SoraSwap.SharedBudget
