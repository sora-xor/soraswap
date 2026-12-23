/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceReads
import SoraSwap.RequestBook

/-! Only submitted addresses for included signer profiles need directory
    entries. Keep the same behavior even for undecodable requests. -/
namespace SoraSwap.SourceDirectory
open MultiSigner (Directory)
open CanonicalRequest (Request)
open WriterBody (Input decode restore)
open RequestBook (Ticket)

variable {ks : List Ticket} {k : Nat} {q : Request} {users other : Directory}
  {t : AssetIntent.Ticket} {f : Input}

def address (q : Request) := BodyCodec.decode q.body "contract_address"

def directory (users : Directory) (ks : List Ticket) : Directory := fun i =>
  ⟨if ks.any (fun t => decide (t.1 = i)) then (users i).account else "",
    fun addr => if ks.any (fun t => decide (t.1 = i ∧ address t.2 = some addr)) then
      (users i).resolve addr else none⟩

def Agree (users other : Directory) (k : Nat) (q : Request) :=
  (users k).account = (other k).account ∧
    ∀ addr, address q = some addr → (users k).resolve addr = (other k).resolve addr

theorem retains (users : Directory) (used : (k,q) ∈ ks) :
    Agree users (directory users ks) k q := by
  simp only [Agree,directory]
  constructor
  · rw [ite_eq_left (List.any_eq_true.mpr ⟨_,used,decide_eq_true rfl⟩)]
  intro addr hit
  rw [ite_eq_left (List.any_eq_true.mpr ⟨_,used,decide_eq_true ⟨rfl,hit⟩⟩)]

theorem withheld (users : Directory) {addr : String}
    (missing : ∀ q, (k,q) ∈ ks → address q ≠ some addr) :
    (directory users ks k).resolve addr = none := by
  simp only [directory]
  split
  · rename_i seen
    obtain ⟨⟨i,q⟩,member,hit⟩ := List.any_eq_true.mp seen
    obtain ⟨rfl,found⟩ := of_decide_eq_true hit
    exact False.elim (missing _ member found)
  rfl

theorem target (ok : decode users k q.body = some f) : address q = some f.address := by
  unfold decode WriterBody.parse at ok
  dsimp only at ok
  split at ok
  · contradiction
  obtain ⟨addr,raw,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases hit
  exact raw

theorem recovered (ok : restore users k q = some t) :
    t.key = k ∧ t.request = q ∧ address q = some t.address := by
  obtain ⟨f,seen,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  cases last
  exact ⟨rfl,rfl,target seen⟩

theorem same (agree : Agree users other k q) : restore users k q = restore other k q := by
  have read : decode users k q.body = decode other k q.body := by
    simp only [decode,WriterBody.parse,agree.1]
    cases raw : BodyCodec.decode q.body "contract_address" with
    | none => simp
    | some addr => simp only [Option.bind_eq_bind,Option.bind_some,agree.2 addr raw]
  rw [restore,restore,← read]
  cases ok : decode users k q.body with
  | none => rfl
  | some f => simp only [Option.bind_eq_bind,Option.bind_some,agree.2 f.address (target ok)]

end SoraSwap.SourceDirectory
