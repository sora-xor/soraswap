/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PaymentControl
import SoraSwap.StateHistory

/-!
State journals include committed calls with no transfers. The payment
replay skips those frames. Its successful walk determines the order,
while the membership certificate suffices for bounds on a ticket read.
-/
namespace SoraSwap.ControlFrame
open AssetIntent (Ticket)
open PaymentControl (Program Row Certified)
open PostedHistory (Batch Policy)
open StateReading (Frame)
open StateCompare (payments)

variable {n : Nat} {p : Program n} {rows : List (Row n)} {row : Row n}
  {bs commits : List (Batch n)} {d : Policy n} {c : StateCell.Codec}
  {fs : List Frame} {f : Frame} {i : Nat} {label : String} {x : AssetValues.Value}

def paid (fs : List Frame) := fs.filter fun f => decide (0 < payments f.events)

private def project (p : Program n) (b : Batch n) :=
  (p.lookup b).map fun a => (a.ticket,b.ops.length)

private theorem frames (lookup : p.lookup = PostedHistory.lookup d)
    (pairs : StateHistory.pairs c d fs commits = true) :
    (commits.filter (fun b => !b.ops.isEmpty)).filterMap (project p) =
      (paid fs).map (fun f => (f.ticket,payments f.events)) := by
  induction fs generalizing commits with
  | nil => cases commits <;> simp_all [StateHistory.pairs,paid]
  | cons f fs ih =>
    cases commits with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨_,hb,_,count,_,issued⟩ := (StateHistory.paired pairs).2 0 f rfl
      cases hb
      have tail := ih (Bool.and_eq_true_iff.mp pairs).2
      unfold paid at tail ⊢
      by_cases empty : b.ops = []
      · simpa [count,empty] using tail
      obtain ⟨a,approved,name⟩ := issued empty
      have hit : project p b = some (f.ticket,payments f.events) := by
        rw [project,lookup,PostedHistory.lookup_iff.mpr approved,Option.map_some,name,count]
      have positive : 0 < payments f.events := by rw [count]; exact List.length_pos_iff.mpr empty
      simp [empty,positive,hit,tail]

private theorem walked {u : p.State} (ok : PaymentControl.walk p u bs = some rows) :
    rows.map (fun row => (row.ticket,row.size)) = bs.filterMap (project p) := by
  induction bs generalizing u rows with
  | nil => cases ok; rfl
  | cons b bs ih =>
    simp only [PaymentControl.walk,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨a,hit,v,_,fields,_,rest,more,eq⟩ := ok
    cases eq
    rw [List.map_cons,ih more,List.filterMap_cons,project,hit]
    rfl

theorem ordered (ok : PaymentControl.make p bs = some rows)
    (lookup : p.lookup = PostedHistory.lookup d)
    (batches : bs = commits.filter (fun b => !b.ops.isEmpty))
    (pairs : StateHistory.pairs c d fs commits = true) :
    rows.map (fun row => (row.ticket,row.size)) =
      (paid fs).map (fun f => (f.ticket,payments f.events)) := by
  rw [walked (PaymentControl.make_iff.mp ok).1,batches,frames lookup pairs]

theorem atIndex (ok : PaymentControl.make p bs = some rows)
    (lookup : p.lookup = PostedHistory.lookup d)
    (batches : bs = commits.filter (fun b => !b.ops.isEmpty))
    (pairs : StateHistory.pairs c d fs commits = true) (hit : rows[i]? = some row) :
    ∃ f, (paid fs)[i]? = some f ∧ row.ticket = f.ticket ∧ row.size = payments f.events := by
  have eq := congrArg (fun xs => xs[i]?) (ordered ok lookup batches pairs)
  simp only [List.getElem?_map,hit,Option.map_some] at eq
  obtain ⟨f,mem,same⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨f,mem,Prod.mk.inj same.symm⟩

private theorem distinct {xs : List (Ticket × Nat)} (nd : (xs.map Prod.fst).Nodup) :
    xs.Nodup :=
  (List.pairwise_map.mp nd).imp fun h eq => h (congrArg Prod.fst eq)

/-- The certificate relates both sets of entries, independently of row order. -/
theorem permutation (cert : Certified p bs rows) (lookup : p.lookup = PostedHistory.lookup d)
    (batches : bs = commits.filter (fun b => !b.ops.isEmpty))
    (pairs : StateHistory.pairs c d fs commits = true) (unique : (fs.map Frame.ticket).Nodup) :
    (rows.map (fun row => (row.ticket,row.size))).Perm
      ((paid fs).map (fun f => (f.ticket,payments f.events))) := by
  apply (List.perm_ext_iff_of_nodup (distinct ?_) (distinct ?_)).mpr
  · rw [← frames lookup pairs,← batches]
    intro entry
    constructor
    · intro hit
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
      have found := (PaymentControl.find_iff cert.unique).mpr ⟨mem,rfl⟩
      obtain ⟨_,l,b,tail,split,_,_,a,_,approved,_,name,size,_⟩ := cert.source _ _ found
      exact List.mem_filterMap.mpr ⟨b,by simp [split],by rw [project,approved,name,size]; rfl⟩
    intro hit
    obtain ⟨b,mem,entryAt⟩ := List.mem_filterMap.mp hit
    obtain ⟨l,r,split⟩ := List.append_of_mem mem
    obtain ⟨z,found,_,_,a,_,approved,_,name,size,_⟩ := cert.each l b r split
    rw [project,approved,Option.map_some] at entryAt
    exact List.mem_map.mpr ⟨z,((PaymentControl.find_iff cert.unique).mp found).1,
      by rw [name,size]; exact Option.some.inj entryAt⟩
  · rw [List.map_map]; exact cert.unique
  · rw [List.map_map]; exact (List.filter_sublist.map Frame.ticket).nodup unique

theorem bounded (cert : Certified p bs rows) (lookup : p.lookup = PostedHistory.lookup d)
    (batches : bs = commits.filter (fun b => !b.ops.isEmpty))
    (pairs : StateHistory.pairs c d fs commits = true) (unique : (fs.map Frame.ticket).Nodup)
    (mem : f ∈ fs) (hit : PaymentControl.read rows f.ticket label i = some x) :
    0 < payments f.events ∧ i < payments f.events := by
  obtain ⟨r,found,lt,_⟩ := PaymentControl.read_iff.mp hit
  obtain ⟨seen,name⟩ := (PaymentControl.find_iff cert.unique).mp found
  have entry := (permutation cert lookup batches pairs unique).mem_iff.mp
    (List.mem_map_of_mem seen)
  obtain ⟨g,yes,eq⟩ := List.mem_map.mp entry
  obtain ⟨same,count⟩ := Prod.mk.inj eq
  have equal := ImageCatalog.unique unique (List.mem_filter.mp yes).1 mem (same.trans name)
  subst g
  exact ⟨of_decide_eq_true (List.mem_filter.mp yes).2,by rw [count]; exact lt⟩

theorem observed {ρ : AssetInstruction.Resolution n} {addr : String}
    (cert : Certified p bs rows) (lookup : p.lookup = PostedHistory.lookup d)
    (batches : bs = commits.filter (fun b => !b.ops.isEmpty))
    (aligned : StateHistory.aligned c d fs commits = true)
    (mem : f ∈ fs) (external : StateReading.external label = true)
    (hit : (StateReading.resolve c (PaymentControl.read rows) fs ρ).storage.observed
      f.ticket addr label i = some x) :
    f.ticket.address = addr ∧ 0 < payments f.events ∧ i < payments f.events := by
  obtain ⟨nd,pairs⟩ := Bool.and_eq_true_iff.mp aligned
  simp only [StateReading.resolve,external,ite_true] at hit
  split at hit
  · exact ⟨‹_›,bounded cert lookup batches pairs (of_decide_eq_true nd) mem hit⟩
  contradiction

end SoraSwap.ControlFrame
