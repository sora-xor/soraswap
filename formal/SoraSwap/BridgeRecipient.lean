/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeExecution
import SoraSwap.BridgePosted
import SoraSwap.CodeC10ArgumentBrowser

/-! Resolve the recipient through the signed argument record and the
actual first-frame table. Separate the opening word and bytes from the
assumption that the helper calls preserve them until the vault test. -/
namespace SoraSwap.BridgeRecipient
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open BridgePosted (Route)
open CodeC10ArgumentBrowser (Seed Bound)
open CodeC10Guest (execute)
open CodeC10GuestCalls (Invocation)
open CodeC10MemoryPort (single)
open CodeC10ByteTrace (state)
open BridgeOperands (HeapAccount Home account agrees)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

def word (j : Invocation) := CodeC10WordMemory.load j.mem ((j.regs 10).toNat + 16)
def opening (j : Invocation) := CodeC10ArgumentBytes.envelope j.mem (word j).toNat

variable {n : Nat} {a : Profile} {chain : UInt16} {t : Ticket} {vs : AssetValues.Values}
  {seed : Seed} {j : Invocation} {ctx : SignedCalls.Context} {d : BrowserSubmission.Delivery ctx}
  {r : Resolution n} {who : Fin n} {home : Nat} {vault : Bytes}

theorem third (sig : t.signature = Route.finalize.signature)
    (typed : AssetValues.decode t.args t.signature.params = some vs) :
    ∃ v, vs[2]? = some ("recipient",v) ∧ v.kind = .account := by
  have table := (AssetValues.decoded typed).1
  rw [sig] at table
  have slot : (AssetValues.schema vs)[2]? = some ⟨"recipient",.account⟩ := by
    rw [table]; rfl
  rw [AssetValues.schema,List.getElem?_map,Option.map_eq_some_iff] at slot
  obtain ⟨⟨key,v⟩,hit,same⟩ := slot
  simp only [AssetABI.Param.mk.injEq] at same
  exact ⟨v,by rw [← same.1]; exact hit,same.2⟩

structure Signed (a : Profile) (chain : UInt16) (t : Ticket) (r : Resolution n)
    (who : Fin n) (j : Invocation) : Prop where
  allocated : 0x100000 ≤ (word j).toNat
  identity : ∃ id, Identifier.Valid a id ∧ Identifier.kind id = .account ∧
    t.args.lookup "recipient" = some (Identifier.text chain id) ∧
    r.account (Identifier.text chain id) = some who ∧
    opening j = some (IdentifierFrame.envelope id) ∧
    (word j).toNat + (IdentifierFrame.envelope id).length ≤ 0x210000

theorem signed (sig : t.signature = Route.finalize.signature)
    (recipient : BridgePosted.account r t "recipient" = some who)
    (bound : Bound a chain d t vs seed j) : Signed a chain t r who j := by
  obtain ⟨arg,_,encoded,started,_⟩ := bound.args
  obtain ⟨v,index,kind⟩ := third sig encoded.typed
  obtain ⟨o,count,f,built,rfl,_⟩ := started.frame
  have live := CodeC10ArgumentRecord.live encoded seed.regs built
  obtain ⟨lookup,w,raw,atW,atRaw,loaded,wire,checked⟩ := live.field _ _ _ index
  obtain ⟨other,atOther,_,valid,_⟩ := CodeC10ArgumentStart.copied built atRaw
  cases Option.some.inj (atW.symm.trans atOther)
  have high : 0x100000 ≤ w.toNat := by
    have owned := (valid.2.2.2.2 0 valid.2.2.2.1).1
    unfold CodeC10ArgumentHeap.Owned at owned
    omega
  obtain ⟨id,ok,isAccount,text,_,envelope,_⟩ := checked.literal .account
    (MixedAtom.type_iff.mpr kind)
  rw [← text] at lookup
  rw [BridgePosted.account,lookup,Option.bind_some] at recipient
  constructor
  · unfold word
    simp only [CodeC10ArgumentStart.input]
    rw [show 16 = 8 * 2 by rfl,loaded]
    exact high
  · refine ⟨id,ok,isAccount,lookup,recipient,?_⟩
    unfold opening word
    simp only [CodeC10ArgumentStart.input]
    rw [show 16 = 8 * 2 by rfl,loaded,envelope,wire]
    exact ⟨rfl,valid.2.2.1⟩

/-- External account directory consistency is needed only on names
that resolve. No uniqueness of a register address is assumed. -/
def Directory (a : Profile) (chain : UInt16) (r : Resolution n) (encode : Fin n → Bytes) :=
  ∀ id, Identifier.Valid a id → Identifier.kind id = .account →
    ∀ i, r.account (Identifier.text chain id) = some i → encode i = IdentifierFrame.envelope id

def At (a : Profile) (j : Invocation) (home : Nat) (vault : Bytes) (s : CodeC10Guest.State) :=
    let i := (state j.image.file s.trail).pc
    agrees a j.ctx s i = true ∧
    (i = 1768 → Home j.image.file home s) ∧
    (i = 1814 → s.regs 9 = word j ∧ account a (single s.space) (word j) = opening j ∧
      HeapAccount a (single s.space) (s.regs 5) vault)

def Retained (a : Profile) (j : Invocation) (home : Nat) (vault : Bytes) :=
  ∀ k < j.steps, ∀ s, execute j.ctx j.root j.regs j.mem k = some s → At a j home vault s

theorem supplied {encode : Fin n → Bytes} (exactIds : Directory a chain r encode)
    (cert : Signed a chain t r who j) (kept : Retained a j home vault) :
    BridgeExecution.Supplied j a home (encode who) vault := by
  obtain ⟨id,valid,kind,_,resolved,read,extent⟩ := cert.identity
  intro k lt s ran
  obtain ⟨host,number,same⟩ := kept k lt s ran
  refine ⟨host,number,fun pc => ?_⟩
  obtain ⟨handle,bytes,found⟩ := same pc
  rw [handle,exactIds id valid kind who resolved]
  exact ⟨⟨cert.allocated,extent,bytes.trans read⟩,found⟩

end SoraSwap.BridgeRecipient
