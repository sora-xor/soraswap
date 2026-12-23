/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteAgreement
import SoraSwap.SiteBounds
import SoraSwap.SourceScope
import SoraSwap.PathCounts

/-!
Minimize the inputs for a single request without a chosen site word.
Retain positions that a successful branch can reach. Mask all other
position-indexed observations and unrelated profiles, targets and quotes.
The shared unindexed configuration and identifier resolvers remain private.
-/
namespace SoraSwap.SiteScope
open SiteCandidates (Context candidates price)
open AssetIntent (Ticket)
open AssetPath (Rule Runs Site)
open AssetInstruction (Resolution)
open SourceScope (Defaults)
open CanonicalRequest (Request)
open Ledger (Op)

variable {n : Nat} {e : Context n} {k : Nat} {q : Request} {t : Ticket}
  {w : List Site} {ops : List (Op n)} {i : Nat} {addr : String}

def reachable (root : String) (i : Nat) :=
  (PathCounts.expected root).any fun p => decide (p.1 ≤ p.2 ∧ i < p.2)

def selected (k : Nat) (q : Request) (t : Ticket) :=
  decide (t.key = k ∧ t.request = q)

def keep (k : Nat) (q : Request) (t : Ticket) (addr : String) (i : Nat) :=
  selected k q t && decide (addr = t.address) && reachable t.signature.root i

def trim (ρ : Resolution n) (k : Nat) (q : Request) : Resolution n :=
  { ρ with storage := { ρ.storage with
      observed := fun t a key i => if keep k q t a i then ρ.storage.observed t a key i else none
      amountAt := fun t a name key i =>
        if keep k q t a i then ρ.storage.amountAt t a name key i else none } }

def isolate (e : Context n) (k : Nat) (q : Request) (f : Defaults n) : Context n :=
  { e with users := SourceDirectory.directory e.users [(k,q)]
           resolve := AmountPrivacy.replace e.resolve (trim e.resolve k q)
           pool := fun t => if selected k q t && (SwapIntent.route t.signature.root).isSome
             then e.pool t else f.pool
           hub := fun t => if selected k q t && (N3xIntent.route t.signature.root).isSome
             then e.hub t else f.hub
           tick := fun t => if selected k q t && t.signature.root == AmountRoute.root
             then e.tick t else none }

theorem hidden (e : Context n) (f : Defaults n)
    (off : t.key ≠ k ∨ t.request ≠ q ∨ addr ≠ t.address ∨ reachable t.signature.root i = false) :
    let s := (isolate e k q f).resolve.storage
    (∀ key, s.observed t addr key i = none) ∧ ∀ name key, s.amountAt t addr name key i = none := by
  have zero : keep k q t addr i = false := by
    simp only [keep,selected,Bool.eq_false_iff]
    grind
  simp [isolate,AmountPrivacy.replace,trim,zero]

theorem outside (e : Context n) (f : Defaults n) (off : t.key ≠ k ∨ t.request ≠ q) :
    let x := isolate e k q f
    x.pool t = f.pool ∧ x.hub t = f.hub ∧ x.tick t = none := by
  have zero : selected k q t = false := by simp [selected]; grind
  simp [isolate,zero]

theorem position {r : Rule} (c : PathCounts.Checked e.entries e.table) (mem : r ∈ e.table) :
    reachable r.entry.name i = true ↔ ∃ w, Runs r.entry.name r.body w ∧ i < w.length := by
  rw [reachable,List.any_eq_true]
  constructor
  · rintro ⟨p,inside,ok⟩
    obtain ⟨lo,hi⟩ := of_decide_eq_true ok
    obtain ⟨w,path,size⟩ := (c.length mem (n := p.2)).mp ⟨p,inside,lo,Nat.le_refl _⟩
    exact ⟨w,path,size.symm ▸ hi⟩
  rintro ⟨w,path,lt⟩
  obtain ⟨p,inside,lo,hi⟩ := (c.length mem).mpr ⟨w,path,rfl⟩
  exact ⟨p,inside,decide_eq_true ⟨Nat.le_trans lo hi,Nat.lt_of_lt_of_le lt hi⟩⟩

theorem retained (used : selected k q t = true) (atSite : reachable t.signature.root i = true) :
    AmountPrivacy.Agrees e.resolve (trim e.resolve k q) t i := by
  simp [AmountPrivacy.Agrees,trim,keep,used,atSite]

theorem cost (f : Defaults n) (used : selected k q t = true)
    (all : ∀ i, i < w.length → reachable t.signature.root i = true) :
    price e t w = price (isolate e k q f) t w := by
  let x := isolate e k q f
  have who : (e.users t.key).account = (x.users t.key).account := by
    have key := of_decide_eq_true used
    exact (SourceDirectory.retains e.users
      (show (t.key,t.request) ∈ [(k,q)] by simp [key])).1
  change price e t w = price x t w
  unfold price
  rw [SourceReads.plan (τ := trim e.resolve k q) (fun j h => retained used (all j h))]
  by_cases tick : t.signature.root = AmountRoute.root
  · have eq : x.tick t = e.tick t := by simp [x,isolate,used,tick]
    simp only [SourceBatch.quote,tick,ite_true,SourceBatch.tickPlan]
    rw [eq]
  simp only [SourceBatch.quote,ite_eq_right tick]
  cases swap : SwapIntent.route t.signature.root with
  | some r =>
    have eq : (x.atWord w).model.pool t = e.pool t := by
      simp [x,Context.atWord,isolate,used,swap]
    simp only [eq,SwapIntent.price,who]
    rfl
  | none =>
    cases hub : N3xIntent.route t.signature.root with
    | some r =>
      have eq : (x.atWord w).model.hub t = e.hub t := by
        simp [x,Context.atWord,isolate,used,hub]
      simp only [eq,N3xIntent.price,who]
      rfl
    | none =>
      exact SiteCandidates.build_eq (a := (e.atWord w).model) (b := (x.atWord w).model)
        rfl _ _ _ _

private theorem selection :
    ops ∈ candidates e k q ↔
    ∃ t, WriterBody.restore e.users k q = some t ∧
      t.check e.network e.users AssetSignatures.all = true ∧ ∃ r ∈ e.table,
        r.entry.name = t.signature.root ∧ ops ∈ SiteCandidates.search e t r := by
  unfold candidates
  cases WriterBody.restore e.users k q with
  | none => simp
  | some ticket =>
    by_cases ok : ticket.check e.network e.users AssetSignatures.all = true
    · simp [ok,List.mem_flatMap,apply_ite (fun xs => ops ∈ xs)]
    simp [ok]

theorem membership (c : PathCounts.Checked e.entries e.table) (f : Defaults n) :
    ops ∈ candidates e k q ↔ ops ∈ candidates (isolate e k q f) k q := by
  have agree := SourceDirectory.retains e.users
    (show (k,q) ∈ [(k,q)] from List.mem_cons_self)
  let x := isolate e k q f
  have same : WriterBody.restore e.users k q = WriterBody.restore x.users k q :=
    SourceDirectory.same agree
  change _ ↔ ops ∈ candidates x k q
  rw [selection,selection,← same]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ok
  obtain ⟨key,req,atAddress⟩ := SourceDirectory.recovered ok
  have used : selected k q t = true := decide_eq_true ⟨key,req⟩
  have auth : (e.users t.key).account = (x.users t.key).account := key.symm ▸ agree.1
  have res : (e.users t.key).resolve t.address = (x.users t.key).resolve t.address := by
    rw [key]; exact agree.2 _ atAddress
  have valid : t.check e.network e.users AssetSignatures.all =
      t.check x.network x.users AssetSignatures.all := by
    simp only [AssetIntent.Ticket.check,auth,res]; rfl
  rw [valid]
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  apply and_congr_right
  intro mem
  apply and_congr_right
  intro named
  rw [SiteCandidates.search_iff,SiteCandidates.search_iff]
  apply exists_congr
  intro word
  apply and_congr_right
  intro path
  have all : ∀ i, i < word.length → reachable t.signature.root i = true := by
    intro i lt
    rw [← named]
    exact (position c mem).mpr ⟨word,path,lt⟩
  have sameRead : ∀ j, j < word.length →
      AmountPrivacy.Agrees e.resolve (trim e.resolve k q) t j :=
    fun j lt => retained used (all _ lt)
  rw [cost f used all,AmountPrivacy.align sameRead]
  rfl

theorem alternatives (c : PathCounts.Checked e.entries e.table) (f : Defaults n) :
    (candidates e k q).Perm (candidates (isolate e k q f) k q) :=
  (List.perm_ext_iff_of_nodup (SiteCandidates.distinct ..) (SiteCandidates.distinct ..)).mpr
    (fun _ => membership c f)

theorem peak (c : PathCounts.Checked e.entries e.table) (f : Defaults n)
    (a : Ledger.Asset) (m : Ledger.Action n → Nat) :
    SiteBounds.peak e a m (k,q) = SiteBounds.peak (isolate e k q f) a m (k,q) := by
  have same := (alternatives (k := k) (q := q) c f).map (Accounting.sumFor a m)
  apply Option.ext
  intro b
  simp only [SiteBounds.peak,List.max?_eq_some_iff,same.mem_iff]

theorem decision (c : PathCounts.Checked e.entries e.table) (f : Defaults n)
    (a : Ledger.Asset) (m : Ledger.Action n → Nat) (limit : Nat) :
    SiteBounds.within e a m (k,q) limit =
      SiteBounds.within (isolate e k q f) a m (k,q) limit := by
  rw [SiteBounds.within,SiteBounds.within,peak c f]

theorem reconstruct (c : PathCounts.Checked e.entries e.table) (f : Defaults n)
    (shape : List AssetAccess.Op) :
    SiteAgreement.reconstruct e k q shape =
      SiteAgreement.reconstruct (isolate e k q f) k q shape := by
  apply Option.ext
  intro xs
  unfold SiteAgreement.reconstruct SiteAgreement.matching
  simp only [SiteAgreement.single_iff ((SiteCandidates.distinct ..).sublist List.filter_sublist),
    List.mem_filter,membership c f]

/-- Answering the limit check at every threshold discloses exactly the
    optional maximum, including the distinction between zero and no price. -/
theorem disclosure (x y : Context n) (a : Ledger.Asset) (m : Ledger.Action n → Nat)
    (key : RequestBook.Ticket) :
    (∀ limit, SiteBounds.within x a m key limit = SiteBounds.within y a m key limit) ↔
      SiteBounds.peak x a m key = SiteBounds.peak y a m key := by
  unfold SiteBounds.within
  constructor
  · intro same
    cases left : SiteBounds.peak x a m key with
    | none =>
      cases right : SiteBounds.peak y a m key with
      | none => rfl
      | some v => have := same v; simp [left,right] at this
    | some u =>
      cases right : SiteBounds.peak y a m key with
      | none => have := same u; simp [left,right] at this
      | some v =>
        have lo := same u
        have hi := same v
        simp [left,right] at lo hi
        exact congrArg some (Nat.le_antisymm hi lo)
  intro eq limit
  rw [eq]

end SoraSwap.SiteScope
