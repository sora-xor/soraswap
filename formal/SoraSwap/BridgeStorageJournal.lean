/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateReplay
import SoraSwap.BridgeStoragePrivacy
import SoraSwap.BridgeStorageEffect

/-! Replay the full storage journal from the same witnesses. A second,
independently authenticated root can confirm the two proposed records. -/
namespace SoraSwap.BridgeStorageJournal
open StateJournal (Event Image needed opening verified accepts run)
open StatePoint (Store Proof read commitment)
open StateRoot (Bytes)
open BridgeStorageDelta (Patch)
open BridgeStorageWire (Scope reserve consumed reads)
open BridgeStorageTrace (Window)
open BridgeStorageReads (paths path Received)
open BridgeStorageTerms (scope)
open BridgeStoragePrivacy (Certified projection)
open BridgeStorageEffect (Effect)
open CodeC10GuestCalls (Invocation)

def keys (g : Scope) := reads.filterMap (path g)

def events (ks : List Bytes) (old : Image) (patch : Patch) :=
  (ks.map fun k => Event.get k (old k)) ++ patch.events

variable {n : Nat} {c : StateCell.Codec} {m : BridgePosted.Manager n}
  {p : BridgeRetirement.Permit n} {coin : String} {j : Invocation}
  {a b : BridgeRetirement.Book n} {r : AssetInstruction.Resolution n}
  {g : Scope} {db after : Store} {ps qs : List Proof} {patch : Patch} {locked : Nat}

theorem actualKeys {ws : List Window}
    (order : ws.map Window.site = reads.map (fun i => (i,0x50)))
    (seen : ∀ w ∈ ws, Received g db w) :
    ws.map (fun w => path g w.site.1) = (keys g).map some ∧ (keys g).length = 25 := by
  have sites : ws.map (fun w => w.site.1) = reads := by
    simpa [Function.comp_def] using congrArg (List.map Prod.fst) order
  have all (xs : List Window) (h : ∀ w ∈ xs, Received g db w) :
      xs.map (fun w => path g w.site.1) =
        ((xs.map (fun w => w.site.1)).filterMap (path g)).map some := by
    induction xs with
    | nil => rfl
    | cons w xs ih =>
      obtain ⟨f,k,src,addr,_⟩ := h w (by simp)
      have key : path g w.site.1 = some (BridgeStorageWire.physical g k) := by
        simp [path,src,BridgeStorageWire.address,addr]
      simp only [List.map_cons,List.filterMap_cons,key,ih (fun v hv => h v (by simp [hv]))]
  have matchKeys := all ws seen
  rw [sites] at matchKeys
  have len : ws.length = reads.length := by simpa using congrArg List.length sites
  exact ⟨matchKeys,by simpa [keys,len,reads] using congrArg List.length matchKeys.symm⟩

theorem replay (ks : List Bytes) (old : Image) :
    needed (events ks old patch) = needed (ks.map (fun k => Event.get k none)) ∧
    run (fun k => some (old k)) (events ks old patch) = true ∧
    (events ks old patch).foldl StateJournal.apply old = patch.stage old := by
  induction ks with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons k ks ih =>
    have step : events (k::ks) old patch = .get k (old k) :: events ks old patch := rfl
    rw [step]
    refine ⟨?_,?_,ih.2.2⟩
    · simp only [needed,List.map_cons,ih.1]
    · simpa only [run,StateJournal.check,decide_true,Bool.true_and,
        StateJournal.stage,Event.write] using ih.2.1

def Recorded (g : Scope) (db : Store) (ps : List Proof) (patch : Patch) :=
  let es := events (keys g) (read db) patch
  Certified (paths g) db ps ∧ es.length = 27 ∧ accepts (commitment db) ps es = true ∧
  StateJournal.Valid (read db) es ∧ es.foldl StateJournal.apply (read db) = patch.stage (read db)

theorem valid (trust : CodeC10Cells.Trust db ps)
    (ok : BridgeStorageAudit.review c m r p coin locked (commitment db) ps j = some patch)
    (ordered : ∃ xs, BridgeStorageTrace.capture j = some xs ∧
      xs.map Window.site = BridgeStoragePlan.suffix 1616) :
    Recorded (scope c m p coin) db ps patch := by
  obtain ⟨shape,_,_,_,ws,_,_,_,_,_,order,seen,_⟩ := BridgeStorageAudit.checked trust ordered ok
  have len := (actualKeys order seen).2
  simp only [BridgeStorageAudit.review,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,check,_⟩ := ok
  simp [guard,BridgeStorageReads.check] at check
  let g := scope c m p coin
  have cert : Certified (paths g) db ps := ⟨trust,shape,check.2.1⟩
  obtain ⟨domain,ran,post⟩ := replay (patch := patch) (keys g) (read db)
  have cover : StateReplay.Covers (opening ps) (read db) (events (keys g) (read db) patch) := by
    intro k mem
    rw [domain] at mem
    change k ∈ paths g at mem
    rw [projection cert,ite_eq_left mem]
  have good := StateJournal.replay (s := fun k => some (read db k))
    (t := read db) (fun _ _ h => Option.some.inj h) ran
  have same : ps.map Proof.path = needed (events (keys g) (read db) patch) := by
    rw [domain]; exact shape
  exact ⟨cert,by simp [events,Patch.events,len],by
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,
      cert.checked⟩,StateReplay.replay cover good⟩,
    good,post⟩

/-- Check only the two touched records at a separately supplied root.
The root's finality and temporal relation to this call are external. -/
def confirm (root : StateRoot.Word) (qs : List Proof) (patch : Patch) :=
  decide (patch.lockPath ≠ patch.messagePath) &&
  decide (qs.map Proof.path = [patch.lockPath,patch.messagePath]) && verified root qs &&
  decide (opening qs patch.lockPath = some (some (BridgeStorageDelta.record patch.remaining))) &&
  decide (opening qs patch.messagePath = some (some BridgeStorageDelta.marker))

theorem exact (cert : Certified [patch.lockPath,patch.messagePath] after qs)
    (separate : patch.lockPath ≠ patch.messagePath) :
    confirm (commitment after) qs patch = true ↔
      read after patch.lockPath = some (BridgeStorageDelta.record patch.remaining) ∧
      read after patch.messagePath = some BridgeStorageDelta.marker := by
  simp [confirm,cert.shape,cert.checked,projection cert,separate]

theorem confirmed (effect : Effect g p a b db patch)
    (trust : CodeC10Cells.Trust after qs)
    (ok : confirm (commitment after) qs patch = true) :
    read after patch.lockPath = patch.stage (read db) patch.lockPath ∧
    read after patch.messagePath = patch.stage (read db) patch.messagePath ∧
    StateCell.decode g.codec reserve.slot (read after patch.lockPath) =
      some (some (.quantity (b.cash.locked p.key))) ∧
    StateCell.decode g.codec consumed.slot (read after patch.messagePath) =
      some (some (.integer 1)) := by
  simp only [confirm,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨disjoint,_⟩,valid⟩,lock⟩,mark⟩ := ok
  have ext := StateJournal.opened trust.fits valid trust.safe
  obtain ⟨_,_,_,_,_,_,_,qty,used,_⟩ := effect
  have reserveEq : read after patch.lockPath = patch.stage (read db) patch.lockPath := by
    rw [ext _ _ lock]
    simp [Patch.stage,Patch.events,StateJournal.apply,Event.write,StateJournal.update,disjoint]
  have markerEq : read after patch.messagePath = patch.stage (read db) patch.messagePath := by
    rw [ext _ _ mark]
    simp [Patch.stage,Patch.events,StateJournal.apply,Event.write,StateJournal.update]
  exact ⟨reserveEq,markerEq,by rw [reserveEq]; exact qty,by rw [markerEq]; exact used⟩

end SoraSwap.BridgeStorageJournal
