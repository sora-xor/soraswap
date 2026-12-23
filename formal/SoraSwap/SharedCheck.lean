/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PostedHistory

/-!
Local checks across all indices with the same public verification key.
Count committed nonempty invocations. Check releases and exposures on
the complete history, including events from nonpaying indices. The
checker does not require private keys or a public index of key aliases.
-/
namespace SoraSwap.SharedCheck
open CanonicalRequest (Bytes Request Accepted signed)
open MultiSigner (Step Call events ledger)
open SignerTimeline (Population Event)
open SignerAudit (Input Hashes inputs)
open PostedHistory (posted batch Batch)
open SigningBoundary (Seed)

abbrev Keys := Nat → Seed
variable {n : Nat} {p : Population} {k j : Nat} {pk : Keys} {sha : Hashes}
  {xs l r : List (Step p n)} {s t : Ledger.State n} {x : Call n} {req : Accepted}
  {ys : List (Input n)} {bs : List (Batch n)}

/-- Compare each observed release using its own hash function. -/
def safe (pk : Keys) (sha : Hashes) (k : Nat) (req : Request) : Input n → Bool
  | .exposure j => decide (pk j ≠ pk k)
  | .release j q browser =>
    if pk j = pk k ∧ signed (sha j) q = signed (sha k) req then
      browser && decide (q = req)
    else true
  | .invoke _ => true

def guard (pk : Keys) (sha : Hashes) (ys : List (Input n)) (b : Batch n) :=
  b.tag.any fun (k,r) => ys.all (safe pk sha k r)

def request (pk : Keys) (b : Batch n) :=
  b.tag.map fun (k,r) => (pk k,r)

def message (pk : Keys) (sha : Hashes) (b : Batch n) :=
  b.tag.map fun (k,r) => (pk k,signed (sha k) r)

def check (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n)) :=
  bs.all (guard pk sha ys) && decide (bs.map (request pk)).Nodup &&
    decide (bs.map (message pk sha)).Nodup

structure Passed (pk : Keys) (sha : Hashes) (ys : List (Input n)) (bs : List (Batch n)) : Prop where
  checked : ∀ b ∈ bs, ∃ k q, b.tag = some (k,q) ∧
    (∀ j, .exposure j ∈ ys → pk j ≠ pk k) ∧
    ∀ j r browser, .release j r browser ∈ ys → pk j = pk k →
      signed (sha j) r = signed (sha k) q → browser = true ∧ r = q
  requests : (bs.map (request pk)).Nodup
  messages : (bs.map (message pk sha)).Nodup

theorem check_iff : check pk sha ys bs = true ↔ Passed pk sha ys bs := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨good,requests⟩,messages⟩
    refine ⟨?_,requests,messages⟩
    intro b h
    have each := good b h
    cases tag : b.tag with
    | none => simp [guard,tag] at each
    | some pair =>
      obtain ⟨k,q⟩ := pair
      have all : ys.all (safe pk sha k q) = true := by simpa [guard,tag] using each
      refine ⟨k,q,rfl,?_,?_⟩
      · intro j seen
        exact of_decide_eq_true (List.all_eq_true.mp all _ seen)
      · intro j r browser seen eq same
        simpa [safe,eq,same] using List.all_eq_true.mp all _ seen
  · intro pass
    refine ⟨⟨?_,pass.requests⟩,pass.messages⟩
    intro b h
    obtain ⟨k,q,tag,clear,issued⟩ := pass.checked b h
    unfold guard
    rw [tag]
    apply List.all_eq_true.mpr
    intro y mem
    cases y with
    | invoke => rfl
    | exposure j => exact decide_eq_true (clear j mem)
    | release j r browser =>
      simp only [safe]
      split
      · rename_i equal
        obtain ⟨rfl,rfl⟩ := issued j r browser mem equal.1 equal.2
        simp
      · rfl

theorem Passed.details (ok : Passed pk sha ys bs) {b : Batch n} (mem : b ∈ bs)
    {q : Request} (tag : b.tag = some (k,q)) :
    (∀ j, .exposure j ∈ ys → pk j ≠ pk k) ∧
    ∀ j r browser, .release j r browser ∈ ys → pk j = pk k →
      signed (sha j) r = signed (sha k) q → browser = true ∧ r = q := by
  obtain ⟨_,_,seen,h⟩ := ok.checked b mem
  rw [tag] at seen
  cases seen
  exact h

theorem Passed.slice {zs : List (Input n)} {cs : List (Batch n)} (ok : Passed pk sha ys bs)
    (observed : zs ⊆ ys) (kept : cs.Sublist bs) : Passed pk sha zs cs := by
  refine ⟨?_,kept.map _ |>.nodup ok.requests,kept.map _ |>.nodup ok.messages⟩
  intro b h
  obtain ⟨k,q,tag,clean,issued⟩ := ok.checked b (kept.subset h)
  exact ⟨k,q,tag,fun j h => clean j (observed h),
    fun j r browser h => issued j r browser (observed h)⟩

/-- Run before reducing the event log. A failed or empty invocation uses
    no request slot, even if it was tagged and approved. -/
def accepted (s : Ledger.State n) (xs : List (Step p n)) :=
  check p.verification p.sha (inputs xs) (posted s xs)

theorem split {a b : List (Step p n)} (ok : accepted s (a ++ b) = true) :
    accepted s a = true ∧ accepted (ledger s a) b = true := by
  unfold accepted at *
  rw [PostedHistory.append,show inputs (a ++ b) = inputs a ++ inputs b by simp [inputs],
    check_iff] at ok
  exact ⟨check_iff.mpr (ok.slice (List.subset_append_left _ _) (List.sublist_append_left _ _)),
    check_iff.mpr (ok.slice (List.subset_append_right _ _) (List.sublist_append_right _ _))⟩

theorem paid (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    batch x ∈ posted s xs := by
  rw [PostedHistory.occurrence loc ran active]
  exact List.mem_append_right _ List.mem_cons_self

theorem tagged (ok : accepted s xs = true) (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ []) :
    ∃ k r, x.tag = some (k,r) := by
  obtain ⟨_,_,hit,_⟩ := (check_iff.mp ok).checked _ (paid loc ran active)
  cases tag : x.tag with
  | none => simp [batch,tag] at hit
  | some pair => exact ⟨pair.1,pair.2,rfl⟩

/-- No later posted call under any alias can reuse either identifier.
    The suffix starts at the actual post-state of the first call. -/
theorem no_reuse (ok : accepted s xs = true) (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ [])
    (tag : x.tag = some (k,req)) {b : Batch n} (later : b ∈ posted t r)
    {q : Request} (other : b.tag = some (j,q)) (aliasKey : p.verification j = p.verification k) :
    q ≠ req.val ∧ signed (p.sha j) q ≠ signed (p.sha k) req.val := by
  obtain ⟨_,requests,messages⟩ := check_iff.mp ok
  rw [PostedHistory.occurrence loc ran active,List.map_append,List.map_cons] at requests messages
  have first := (List.nodup_cons.mp ((List.sublist_append_right _ _).nodup requests)).1
  have second := (List.nodup_cons.mp ((List.sublist_append_right _ _).nodup messages)).1
  constructor
  · intro eq
    exact first (List.mem_map.mpr ⟨b,later,by simp [request,other,aliasKey,eq,batch,tag]⟩)
  · intro eq
    exact second (List.mem_map.mpr ⟨b,later,by simp [message,other,aliasKey,eq,batch,tag]⟩)

def observed {n : Nat} (j : Nat) (e : BrowserSubmission.Event (p.context j)) : Input n :=
  .release j e.project.req (match e with | .browser _ => true | .other _ => false)

theorem leaked (h : Event.exposeKey j ∈ events xs) : Input.exposure j ∈ inputs xs := by
  obtain ⟨step,here,what⟩ := List.mem_filterMap.mp h
  cases step with
  | invoke => contradiction
  | observe e =>
    cases what
    exact List.mem_filterMap.mpr ⟨_,here,rfl⟩

theorem released {e : BrowserSubmission.Event (p.context j)} (h : .send j e ∈ events xs) :
    observed j e ∈ inputs xs := by
  obtain ⟨step,here,what⟩ := List.mem_filterMap.mp h
  cases step with
  | invoke => contradiction
  | observe y =>
    cases what
    exact List.mem_filterMap.mpr ⟨_,here,by cases e <;> rfl⟩

structure Clear (xs : List (Step p n)) (k : Nat) (req : Accepted) : Prop where
  clean : ∀ j, p.verification j = p.verification k → Event.exposeKey j ∉ events xs
  browser : ∀ j (e : BrowserSubmission.Event (p.context j)), .send j e ∈ events xs →
    p.verification j = p.verification k →
    signed (p.sha j) e.project.req = signed (p.sha k) req.val →
    ∃ d, e = .browser d ∧ req.val = d.sent.req

theorem cleared (ok : accepted s xs = true) (loc : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) (active : x.inv.ops ≠ [])
    (tag : x.tag = some (k,req)) : Clear xs k req := by
  have identified : (batch x).tag = some (k,req.val) := by simp [batch,tag]
  obtain ⟨clean,all⟩ := (check_iff.mp ok).details (paid loc ran active) identified
  refine ⟨fun j eq bad => clean j (leaked bad) eq,?_⟩
  intro j e member eq same
  have good := all j _ _ (released member) eq same
  cases e with
  | browser d => exact ⟨d,rfl,good.2.symm⟩
  | other e => exact False.elim (Bool.false_ne_true good.1)

/-- Checks at the boundary between adjacent histories. Keep both
    directions of observation: later exposures affect earlier payments. -/
def compatible (pk : Keys) (sha : Hashes) (left right : List (Input n))
    (a b : List (Batch n)) : Prop :=
  a.all (guard pk sha right) = true ∧ b.all (guard pk sha left) = true ∧
  (∀ v ∈ a, ∀ w ∈ b, request pk v ≠ request pk w) ∧
  (∀ v ∈ a, ∀ w ∈ b, message pk sha v ≠ message pk sha w)

private theorem guard_append (left right : List (Input n)) (b : Batch n) :
    guard pk sha (left ++ right) b = (guard pk sha left b && guard pk sha right b) := by
  unfold guard
  cases b.tag with
  | none => rfl
  | some pair =>
    obtain ⟨k,q⟩ := pair
    exact List.all_append

theorem join (s : Ledger.State n) (a b : List (Step p n)) :
    accepted s (a ++ b) = true ↔
      accepted s a = true ∧ accepted (ledger s a) b = true ∧
      compatible p.verification p.sha (inputs a) (inputs b)
        (posted s a) (posted (ledger s a) b) := by
  have disjoint {α : Type} (f : Batch n → α) (l r : List (Batch n)) :
      ((l ++ r).map f).Nodup ↔
        (l.map f).Nodup ∧ (r.map f).Nodup ∧ ∀ x ∈ l, ∀ y ∈ r, f x ≠ f y := by
    simp only [List.map_append,List.nodup_append,List.mem_map]
    grind
  simp only [accepted,check,PostedHistory.append,show inputs (a ++ b) = inputs a ++ inputs b by simp [inputs],
    List.all_append,disjoint,decide_eq_true_eq,Bool.and_eq_true,compatible,List.all_eq_true,guard_append]
  grind

end SoraSwap.SharedCheck
