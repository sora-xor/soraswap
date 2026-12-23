/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmSlots
import SoraSwap.CodeC10DlmmBook
import SoraSwap.CodeC10DlmmSlot

/-! Require a present stored record for every allocated slot on either
side of the tracked market, including zero shares. This checks the local
directory in both directions for precisely those slots. -/
namespace SoraSwap.CodeC10DlmmRoster
open LiquidityPosted (State Ready Manager)
open LiquidityHistory (lookup)
open StatePoint (Proof Store commitment)
open StateRoot (Word)
open StateCell (Codec)
open CodeC10DlmmSlot (Trusted key load)
open DlmmPosition (values compareSlot)
open DlmmSlots (indices)
open PostedHistory (Policy)

variable {n : Nat} {c : Manager n} {s : State n} {d : Policy n} {db : Store}
    {codec : Codec} {ps : List Proof} {is : List (Int × Nat)}
    {p : Proof} {k : Int} {i : Nat} {root : Word}

def one (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (root : Word) (slot : Int × Nat) (p : Proof) :=
  let (k,i) := slot
  let raw := c.name k i
  decide (c.identify raw = some (k,i)) &&
    (load codec c.pool.poolAddress raw root p).any fun record =>
      Option.isSome record && compareSlot d.resolve.account c s k i record

def scan (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (root : Word) : List (Int × Nat) → List Proof → Bool
  | [],[] => true
  | slot :: slots,p :: ps =>
      one codec d c s root slot p && scan codec d c s root slots ps
  | _,_ => false

def check (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (root : Word) (ps : List Proof) :=
  decide (ps.map Proof.path).Nodup && scan codec d c s root (indices s) ps

def Trust (db : Store) (ps : List Proof) := ∀ p ∈ ps, Trusted db p

def Stored (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (db : Store) (k : Int) (i : Nat) (p : Proof) :=
  c.identify (c.name k i) = some (k,i) ∧
  key codec c.pool.poolAddress (c.name k i) = some p.path ∧
  StatePoint.verify (commitment db) p.path p = true ∧
  ∃ a b q data, d.resolve.account a = some (c.cfg.owner k i) ∧
    lookup s.now k true i = some b ∧ lookup s.now k false i = some q ∧ b.shares = q.shares ∧
    StatePoint.read db p.path = some data ∧ p.answer.result = some data ∧
    CodeC10DlmmSlot.decode codec (some data) = some (some (values a k b q))

theorem stored (trust : Trusted db p)
    (ok : one codec d c s (commitment db) (k,i) p = true) :
    Stored codec d c s db k i p := by
  simp only [one,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨name,_,hit,⟨xs,rfl⟩,valid⟩ := ok
  obtain ⟨b,q,a,left,right,owner,same,rfl⟩ := DlmmPosition.slot.mp valid
  obtain ⟨path,answer,parsed⟩ := CodeC10DlmmSlot.bound trust hit
  obtain ⟨_,bytes,read,_⟩ := CodeC10DlmmSlot.present trust hit
  rw [read] at parsed
  exact ⟨name,path,(CodeC10DlmmSlot.accepted.mp hit).2.1,
    a,b,q,bytes,owner,left,right,same,read,answer.trans read,parsed⟩

theorem matched (ok : scan codec d c s root is ps = true) :
    is.length = ps.length ∧
    ∀ (j : Nat) slot, is[j]? = some slot → ∃ p, ps[j]? = some p ∧
      one codec d c s root slot p = true := by
  induction is generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl,by simp⟩
    | cons => contradiction
  | cons slot slots ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨size,more⟩ := ih tail
      refine ⟨congrArg Nat.succ size,?_⟩
      intro j u atSlot
      cases j with
      | zero =>
        cases Option.some.inj atSlot
        exact ⟨p,rfl,head⟩
      | succ j => exact more j u atSlot

structure Holders (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (db : Store) (ps : List Proof) : Prop where
  size : (indices s).length = ps.length
  unique : (indices s).Nodup
  distinct : (ps.map Proof.path).Nodup
  indexed : ∀ (j : Nat) k i, (indices s)[j]? = some (k,i) →
    ∃ p, ps[j]? = some p ∧ Stored codec d c s db k i p
  covered : ∀ k ∈ s.market.keys, ∀ side i pos, lookup s.now k side i = some pos →
    ∃ p ∈ ps, Stored codec d c s db k i p

theorem authenticated (ready : Ready c s) (trust : Trust db ps)
    (ok : check codec d c s (commitment db) ps = true) :
    Holders codec d c s db ps := by
  obtain ⟨distinct,run⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,each⟩ := matched run
  have indexed : ∀ (j : Nat) k i, (indices s)[j]? = some (k,i) →
      ∃ p, ps[j]? = some p ∧ Stored codec d c s db k i p := by
    intro j k i hit
    obtain ⟨p,atProof,valid⟩ := each j _ hit
    exact ⟨p,atProof,stored (trust p (List.mem_of_getElem? atProof)) valid⟩
  refine ⟨size,DlmmSlots.nodup s,of_decide_eq_true distinct,indexed,?_⟩
  intro k seen side i pos hit
  obtain ⟨j,atSlot⟩ := List.getElem?_of_mem ((DlmmSlots.mem ready side).mpr ⟨seen,pos,hit⟩)
  obtain ⟨p,atProof,bound⟩ := indexed j k i atSlot
  exact ⟨p,List.mem_of_getElem? atProof,bound⟩

theorem rejected (wrong : (indices s).length ≠ ps.length) :
    check codec d c s root ps = false := by
  cases result : check codec d c s root ps with
  | false => rfl
  | true => exact (wrong (matched (Bool.and_eq_true_iff.mp result).2).1).elim

/-- The decoded owner, shares and growth checkpoints are the inputs to
the per-slot claim whose sum is bounded by the two stored fee pots. -/
theorem entitlements (ok : Stored codec d c s db k i p) (side : Bool) (tick : Nat) :
    ∃ a b q, d.resolve.account a = some (c.cfg.owner k i) ∧
      CodeC10DlmmSlot.decode codec (StatePoint.read db p.path) = some (some (values a k b q)) ∧
      DlmmSlots.shares s side (k,i) = b.shares ∧
      DlmmSlots.payout s side tick (k,i) =
        BinFees.payout (s.now.inventory k side).growth tick (if side then b else q) := by
  obtain ⟨_,_,_,a,b,q,data,owner,left,right,equal,read,_,parsed⟩ := ok
  refine ⟨a,b,q,owner,by rw [read,parsed],?_⟩
  cases side
  · simp [DlmmSlots.shares,DlmmSlots.payout,DlmmSlots.project,right,equal]
  · simp [DlmmSlots.shares,DlmmSlots.payout,DlmmSlots.project,left]

theorem accounted {names : CodeC10DlmmLayout.Names}
    (ready : Ready c s) (book : CodeC10DlmmBook.Bound codec d c s names db)
    (ok : Holders codec d c s db ps) (side : Bool) {tick : Nat} (positive : 0 < tick) :
    let rows := s.market.keys.map (DlmmCustody.view s)
    let pots := DlmmCustody.pots rows side
    (∀ k ∈ s.market.keys, ((DlmmSlots.slots s k).map (DlmmSlots.shares s side)).sum =
      (DlmmCustody.view s k).total) ∧
    ((indices s).map (DlmmSlots.accrued s side)).sum ≤ pots * BinFees.scale ∧
    ((indices s).map (DlmmSlots.payout s side tick)).sum ≤ pots ∧
    ∀ (j : Nat) k i, (indices s)[j]? = some (k,i) →
      ∃ p, ps[j]? = some p ∧ Stored codec d c s db k i p := by
  obtain ⟨fees,claims⟩ := book.custody.funding side
  exact ⟨fun _ key => DlmmSlots.supply ready key side,
    Nat.le_trans (Nat.le_of_eq (DlmmSlots.fees ready side)) fees,
    Nat.le_trans (Nat.le_of_eq (DlmmSlots.claims ready side tick)) (claims tick positive),
    ok.indexed⟩

end SoraSwap.CodeC10DlmmRoster
