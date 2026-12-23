/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalLedger
import SoraSwap.CodeC10ChildJournal

/-! The register decoder and public service reader must agree on every
typed operand. Recover that fact by comparing their two outputs, including
the home domain which is absent from the ledger operation. -/
namespace SoraSwap.CodeC10HostInput
open CodeC10HostFrame (Bank Decoder Abi Ready Typed decode visible read release expected viewed)
open CodeC10ChildJournal (Observation)
open CodeC10Events (service)
open CodePublicFrame (Reader recover)
open CodePolicy (number)
open CodePublish (frame)

variable {n : Nat} {e : Observation} {d : Decoder n} {r : Reader n} {b : Bank}
    {o : Ledger.Op n}

private theorem domain {home : String} (ok : d.registration b = some home) :
    d.read (b 14) = some (.domain home) := by
  obtain ⟨z,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases z <;> try contradiction
  obtain ⟨_,_,after⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,got,next⟩ := Option.bind_eq_some_iff.mp after
  cases v <;> try contradiction
  cases Option.some.inj next
  exact got

theorem typed (paid : decode d (number e.card.op) b = some (expected (viewed e b) o))
    (rec : recover r (viewed e b) = some o) : Typed d r e b := by
  unfold Typed
  unfold viewed at rec paid
  cases op : e.card.op <;> rw [op] at rec paid
  all_goals simp [frame,number,recover,Option.bind_eq_some_iff] at rec
  all_goals simp [decode,number,expected,CodeC10Exposure.domain,frame,
    Option.bind_eq_some_iff,guard] at paid
  case register =>
    obtain ⟨a,got,rfl⟩ := rec
    obtain ⟨_,x,hit,dom,h⟩ := paid
    cases h
    exact ⟨hit.trans got.symm,domain dom⟩
  case mint | burn =>
    obtain ⟨a,got,i,who,q,qty,rfl⟩ := rec
    obtain ⟨_,u,usr,x,asset,y,amount,h⟩ := paid
    cases h
    exact ⟨usr.trans who.symm,asset.trans got.symm,amount.trans qty.symm⟩
  case transfer =>
    obtain ⟨a,got,i,src,j,dst,q,qty,rfl⟩ := rec
    obtain ⟨_,u,fromId,v,toId,x,asset,y,amount,_,h⟩ := paid
    cases h
    exact ⟨fromId.trans src.symm,toId.trans dst.symm,asset.trans got.symm,amount.trans qty.symm⟩

theorem released (ok : release e = some b) : service e = viewed e b := by
  simp only [release,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨bank,selected,t,published,rfl⟩ := ok
  simp only [service,CodeC10Events.observed,CodeC10Visible.observe,selected,published,
    bind,pure,Option.bind_some,Option.map_some,viewed]

theorem ready (abi : Abi d e) (paid : read d e = some (expected (service e) o))
    (rec : recover r (service e) = some o) : Ready d r e := by
  refine ⟨abi,?_,?_⟩
  · apply Decidable.byContradiction
    intro h
    rw [CodeC10HostFrame.hidden (Bool.eq_false_iff.mpr h)] at paid
    contradiction
  · intro w found
    rw [CodeC10HostFrame.read,found,Option.bind_some,released found] at paid
    exact typed paid ((released found) ▸ rec)

end SoraSwap.CodeC10HostInput
