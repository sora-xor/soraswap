/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WalletBounds

/-!
Count complete browser requests including clock and nonce. The effect audit
enforces uniqueness of (credential, signing message) on all posted calls.
Projecting onto one wallet's charged requests retains uniqueness, without
assuming distinct request bodies or an injective digest.
-/
namespace SoraSwap.RequestBook
open MultiSigner (Step Call ledger events)
open SignerTimeline (Population)
open BodyBook (Body paid)
open CanonicalRequest (Request Bytes signed)
open WalletBounds (Loss charges)
open Ledger (Asset State)
open EffectAudit (accept batches message)

abbrev Ticket := Nat × Request

variable {n : Nat} {p : Population} {s : State n} {xs : List (Step p n)}
  {w : Fin n} {assets : Bool → Asset} {users : MultiSigner.Directory}
  {allow : EffectAudit.Permits n}

def body (t : Ticket) : Body := (t.1,t.2.body)

def browser : SignerTimeline.Event p → Option Ticket
  | .send k (.browser delivery) => some (k,delivery.sent.req)
  | _ => none

def book (xs : List (Step p n)) := BodyBook.unique ((events xs).filterMap browser)

def limit (price : Body → Nat) (xs : List (Step p n)) := ((book xs).map (price ∘ body)).sum

def tag (x : Call n) : Option Ticket := x.tag.map fun t => (t.1,t.2.val)

def tickets (s : State n) (w : Fin n) (assets : Bool → Asset) : List (Step p n) → List Ticket
  | [] => []
  | .observe _ :: rest => tickets s w assets rest
  | .invoke x :: rest =>
    let t := paid s x
    let later := tickets t w assets rest
    if Loss s t w assets then (tag x).toList ++ later else later

def sign (sha : Nat → Bytes → Bytes) (t : Ticket) := some (t.1,signed (sha t.1) t.2)

theorem projection (s : State n) (w : Fin n) (assets : Bool → Asset) (xs : List (Step p n)) :
    (tickets s w assets xs).map body = charges s w assets xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | observe _ => exact ih s
    | invoke x =>
      simp only [tickets,charges]
      split
      · cases h : x.tag <;> simp [tag,BodyBook.label,h,ih,body]
      exact ih _

theorem ordered (s : State n) (w : Fin n) (assets : Bool → Asset) (xs : List (Step p n)) :
    ((tickets s w assets xs).map (sign p.sha)).Sublist
      ((batches s (SignerAudit.inputs xs)).map (message p.sha)) := by
  induction xs generalizing s with
  | nil => exact .slnil
  | cons e rest ih =>
    cases e with
    | observe e =>
      cases e with
      | send _ event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change List.Sublist _ ((batches s (.invoke x :: SignerAudit.inputs rest)).map (message p.sha))
      cases ran : Ledger.run x.inv.auth s x.inv.ops with
      | none =>
        have no : ¬ Loss s s w assets := by simp [Loss]
        simpa only [tickets,paid,Ledger.commit,batches,ran,Option.getD_none,ite_eq_right no] using ih s
      | some t =>
        by_cases empty : x.inv.ops = []
        · simp [empty,Ledger.run] at ran
          subst t
          simpa [tickets,paid,Ledger.commit,batches,Ledger.run,Loss,empty] using ih s
        simp only [tickets,paid,Ledger.commit,batches,ran,Option.getD_some,List.isEmpty_iff,ite_eq_right empty,List.map_cons]
        split
        · cases h : x.tag with
          | none => simpa [tag,h] using (ih t).cons (message p.sha x)
          | some y =>
            simp only [tag,message,h,Option.map_some,Option.toList_some,List.cons_append,
              List.nil_append,List.map_cons]
            exact (ih t).cons_cons _
        exact (ih t).cons _

private theorem pull {α β : Type} {f : α → β} {l : List α} (once : (l.map f).Nodup) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp once
    exact List.nodup_cons.mpr ⟨fun mem => no (List.mem_map_of_mem mem),ih rest⟩

theorem unique (ok : accept users s xs allow = true) (w : Fin n) (assets : Bool → Asset) :
    (tickets s w assets xs).Nodup ∧ (book xs).Nodup := by
  simp only [accept,EffectAudit.replay,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨pull ((ordered s w assets xs).nodup ok.1.2),BodyBook.once _⟩

theorem charged {t : Ticket} (hit : t ∈ tickets s w assets xs) :
    ∃ l x r, xs = l ++ .invoke x :: r ∧ tag x = some t ∧
      x.inv.ops ≠ [] ∧ Ledger.run x.inv.auth (ledger s l) x.inv.ops = some (paid (ledger s l) x) ∧
      Loss (ledger s l) (paid (ledger s l) x) w assets := by
  induction xs generalizing s with
  | nil => contradiction
  | cons e rest ih =>
    cases e with
    | observe event =>
      obtain ⟨l,x,r,split,more⟩ := ih hit
      exact ⟨.observe event :: l,x,r,by rw [split]; rfl,more⟩
    | invoke x =>
      rw [tickets] at hit
      by_cases head : tag x = some t ∧ Loss s (paid s x) w assets
      · refine ⟨[],x,rest,rfl,head.1,?_,?_,head.2⟩
        · intro empty
          simp [Loss,paid,Ledger.commit,empty,Ledger.run] at head
        change Ledger.run x.inv.auth s x.inv.ops = some (paid s x)
        unfold paid Ledger.commit
        cases h : Ledger.run x.inv.auth s x.inv.ops with
        | none => simp [Loss,paid,Ledger.commit,h] at head
        | some _ => rfl
      have later : t ∈ tickets (paid s x) w assets rest := by
        split at hit
        · exact (List.mem_append.mp hit).resolve_left (fun m => head ⟨by simpa using m,by assumption⟩)
        exact hit
      obtain ⟨l,y,r,split,more⟩ := ih later
      exact ⟨.invoke x :: l,y,r,by rw [split]; rfl,more⟩

theorem earlier (ok : accept users s xs allow = true) {t : Ticket}
    (hit : t ∈ tickets s w assets xs) :
    t ∈ book xs := by
  obtain ⟨l,x,r,split,actual,active,ran,_⟩ := charged hit
  obtain ⟨k,req,source,_,⟨_,delivery,left,right,atEvent,_,same,_⟩,_⟩ :=
    EffectAudit.atCall ok split ran active
  simp only [tag,source,Option.map_some,Option.some.injEq] at actual
  subst t
  unfold book
  rw [BodyBook.membership,List.mem_filterMap]
  refine ⟨.send k (.browser delivery),?_,by simp [browser,same]⟩
  have mem : SignerTimeline.Event.send k (.browser delivery) ∈ events l := by rw [atEvent]; simp
  simp [split,events] at mem ⊢
  exact .inl mem

theorem bounded (ok : accept users s xs allow = true)
    (w : Fin n) (assets : Bool → Asset) (price : Body → Nat) :
    ((charges s w assets xs).map price).sum ≤ limit price xs := by
  rw [← projection,List.map_map]
  exact BodyBook.bounded _ _ _ (unique ok w assets).1 (fun _ mem => earlier ok mem)

/-- Every distinct, observed sublist of tickets has an exact complement
    in the browser book, including submissions refused by the host. -/
def remaining (xs : List (Step p n)) (used : List Ticket) :=
  (book xs).filter fun t => decide (t ∉ used)

theorem partition {used : List Ticket} (once : used.Nodup) (subset : used ⊆ book xs) :
    (used ++ remaining xs used).Nodup ∧
    ∀ t, t ∈ used ++ remaining xs used ↔ t ∈ book xs := by
  have unique : (book xs).Nodup := BodyBook.once _
  constructor
  · refine List.nodup_append.mpr ⟨once,unique.filter _,?_⟩
    intro a paid b extra same
    cases same
    exact (of_decide_eq_true (List.mem_filter.mp extra).2) paid
  intro t
  rw [List.mem_append,remaining,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun h => h.elim (fun mem => subset mem) And.left
  intro hit
  by_cases paid : t ∈ used
  · exact .inl paid
  exact .inr ⟨hit,paid⟩

theorem reconcile {used : List Ticket} (once : used.Nodup) (subset : used ⊆ book xs) (price : Body → Nat) :
    limit price xs = (used.map (price ∘ body)).sum + ((remaining xs used).map (price ∘ body)).sum := by
  obtain ⟨good,iff⟩ := partition once subset
  have unique : (book xs).Nodup := BodyBook.once _
  have eq := Nat.le_antisymm
    (BodyBook.bounded _ _ (price ∘ body) unique (fun t h => (iff t).mpr h))
    (BodyBook.bounded _ _ _ good (fun t h => (iff t).mp h))
  rw [List.map_append,List.sum_append] at eq
  exact eq

end SoraSwap.RequestBook
