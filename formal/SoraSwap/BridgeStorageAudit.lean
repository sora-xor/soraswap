/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeStorageTerms
import SoraSwap.BridgeStorageDelta

/-! Replay the private observations from a single invocation. Reject a
missing path, an unverified root, a stale read, or a different posting. -/
namespace SoraSwap.BridgeStorageAudit
open BridgeStorageWire (Scope reads)
open BridgeStorageTrace (Window capture history)
open BridgeStorageReads (paths data Received)
open BridgeStorageTerms (scope required)
open BridgeStorageDelta (Verified Patch)
open BridgeRetirement (Permit)
open BridgePosted (Manager)
open AssetInstruction (Resolution)
open StatePoint (Store Proof commitment)
open StateJournal (opening)
open CodeC10Cells (Trust actual)
open CodeC10GuestCalls (Invocation)
open BridgeClaims (units)
open StateCell (Codec)

variable {n : Nat}

def finish (g : Scope) (locked amount : Nat) : List Window → Option Patch
  | [test, sub, lock, mark] => BridgeStorageDelta.review g locked amount test sub lock mark
  | _ => none

def review (c : Codec) (m : Manager n) (r : Resolution n) (p : Permit n)
    (coin : String) (locked : Nat) (root : StateRoot.Word) (proofs : List Proof)
    (j : Invocation) : Option Patch := do
  let g := scope c m p coin
  let xs ← capture j
  guard (BridgeStorageReads.check g root proofs (xs.take reads.length))
  guard (required m r p coin locked (data g (opening proofs)))
  finish g locked (units p.payout) (xs.drop reads.length)

def Evidence (c : Codec) (m : Manager n) (r : Resolution n) (p : Permit n)
    (coin : String) (locked : Nat) (db : Store) (proofs : List Proof)
    (j : Invocation) (patch : Patch) :=
  let g := scope c m p coin
  proofs.map Proof.path = paths g ∧ (proofs.map Proof.path).Nodup ∧
  required m r p coin locked (data g (actual db)) ∧
  (∀ vs, j.history = some vs → history j.ctx vs = BridgeStoragePlan.suffix 1616) ∧
  ∃ ws test sub lock mark, capture j = some (ws ++ [test, sub, lock, mark]) ∧
    ws.map Window.site = reads.map (fun i => (i,0x50)) ∧ (∀ w ∈ ws, Received g db w) ∧
    test.site = (1782,0x1014d) ∧ sub.site = (1795,0x10144) ∧
    lock.site = (1813,0x51) ∧ mark.site = (1851,0x51) ∧
    Verified g locked (units p.payout) test sub lock mark patch

variable {c : Codec} {m : Manager n} {r : Resolution n} {p : Permit n} {coin : String}
  {locked : Nat} {db : Store} {proofs : List Proof} {j : Invocation} {patch : Patch}

theorem checked (trust : Trust db proofs)
    (ordered : ∃ xs, capture j = some xs ∧ xs.map Window.site = BridgeStoragePlan.suffix 1616)
    (ok : review c m r p coin locked (commitment db) proofs j = some patch) :
    Evidence c m r p coin locked db proofs j patch := by
  obtain ⟨xs,hit,order⟩ := ordered
  have recorded := fun vs (h : j.history = some vs) =>
    (BridgeStorageTrace.history_eq hit h).symm.trans order
  rw [BridgeStorageWire.order] at order
  obtain ⟨ws,tail,rfl,sites,last⟩ := List.map_eq_append_iff.mp order
  simp only [List.map_eq_cons_iff,List.map_eq_nil_iff] at last
  obtain ⟨test,_,rfl,t,sub,_,rfl,s,lock,_,rfl,l,mark,_,rfl,b,rfl⟩ := last
  have len : reads.length = ws.length := by simpa using (congrArg List.length sites).symm
  simp only [review,hit,bind,Option.bind_some,len,List.take_left,List.drop_left,finish,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,checked,_,typed,delta⟩ := ok
  simp [guard] at checked typed
  obtain ⟨keys,unique,got,agree⟩ := BridgeStorageReads.exact trust checked sites
  rw [agree] at typed
  exact ⟨keys,unique,typed,recorded,ws,test,sub,lock,mark,hit,sites,got,t,s,l,b,
    BridgeStorageDelta.checked delta⟩

theorem hidden {f mem root} (start : CodeC10Guest.setup j.ctx j.root j.regs = some f)
    (change : CodeC10GuestPrivacy.Fresh f j.mem mem) :
    review c m r p coin locked root proofs j =
      review c m r p coin locked root proofs {j with mem := mem} := by
  simp only [review,BridgeStorageTrace.hidden start change]

end SoraSwap.BridgeStorageAudit
