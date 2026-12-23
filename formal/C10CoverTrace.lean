/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverHistory
import C10CoverGas
import NativeC10PriceReceipt

/-! Feed the actual browser invocation through the child, principal and
price checks. The separate native journal gate still needs an independent
registry and chain capture. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest ctx visit mask event payment single position reader settings)
open GuestChildren (env)
open IdentifierSamples (profile)
open Ledger (State Admit)
open CodeC10GuestCalls (place)
open CodeC10ChildTree (Output)
open NativeC10ChildReceipt (Transcript Pair)
open CodeC10ChildJournal (Observation)
open CodeC10HostQueue (Input)
open CodeC10PrincipalBatch (scan)
open PostedHistory (posted batch)
open CodeC10GuestQueue (reads requests)
open CodeC10Exposure (ops)
open CodeC10PriceDebit (Payment Reading)

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def trace (s : State 2) (allow : Admit 2) (m : WriterAmounts.Model 2) : Transcript 2 :=
  ⟨users,s,steps allow,config,m,fun _ => none⟩

def host (e : Observation) : Input 2 := ⟨e,reader,(settings reader).origin⟩

def output : Output := ⟨[],[⟨[],place guest visit⟩]⟩
def pair : Pair := (guest,output)

variable {s t : State 2} {allow : Admit 2} {e : Observation}

theorem tree : CodeC10ChildTree.run env 1 guest [] = some output := by
  have allowed : CodeC10ChildLaunch.admits env.files env.bundle guest :=
    CodeC10ChildLaunch.admitted.mpr GuestCover.journal.1.1
  simp only [CodeC10ChildTree.run,guard,allowed,↓reduceIte,bind,pure,Option.bind_some,single,
    CodeC10ChildTree.walk,position.2.2,show (0x2c : Nat) ≠ 0xa9 by decide]
  rfl

private theorem post {x : Pair}
    (done : CodeC10DeliveryTree.replay profile 1 x.1 x.2.children [] = true)
    (bill : CodeC10ReturnTree.replay profile env 1 x.1 x.2.children [] [] = some []) :
    NativeC10ReturnReceipt.restricted profile env 1 [] [] [] (some x) = some (x,[]) := by
  have marked : CodeC10CallRestrictions.restrict 1 [] [] = some [] := rfl
  simp only [NativeC10ReturnReceipt.restricted,marked,NativeC10ReturnReceipt.verify,
    NativeC10DeliveryReceipt.verify,bind,pure,Option.bind_some,done,guard,↓reduceIte,bill]

theorem delivered : NativeC10ReturnReceipt.restricted profile env 1 [] [] [] (some pair) =
    some (pair,[]) := by
  have none : CodeC10DeliveryTree.visits [visit] = [] := by
    simp [CodeC10DeliveryTree.visits,position.2.2]
  have done : CodeC10DeliveryTree.replay profile 1 guest [] [] = true := by
    rw [CodeC10DeliveryTree.replay,single,Option.any_some,none]
    rfl
  have bill : CodeC10ReturnTree.replay profile env 1 guest [] [] [] = some [] := by
    rw [CodeC10ReturnTree.replay,single]
    simp only [bind,Option.bind_some,none,CodeC10ReturnTree.walk,Nat.zero_le,↓reduceIte]
  exact post (x := pair) done bill

theorem approvedPayment (m : WriterAmounts.Model 2) (entries : m.entries = bundle)
    (ok : Ledger.run allow s [payment.op] = some t) (e : Observation) :
    CodeC10ArgumentPayment.Paid profile chain seed guest
      ((trace s allow m).record [host e]) (invoke allow) approval accepted delivery := by
  have one : posted s (steps allow) = [batch (invoke allow)] := by
    rw [history,ok]; rfl
  have complete : AssetABI.Complete m.entries AssetSignatures.all := entries.symm ▸ abiChecked
  exact CodeC10ArgumentPayment.paid complete one (approved allow) rfl
    List.mem_cons_self rfl (launched ok)

theorem ordered (m : WriterAmounts.Model 2) (e : Observation)
    (ok : Ledger.run allow s [payment.op] = some t) :
    ops ((trace s allow m).record [host e]) = [payment.op] := by
  change (MultiSigner.journal s (steps allow)).map MultiSigner.Row.op = _
  rw [steps,MultiSigner.journal,MultiSigner.journal,
    show (invoke allow).inv.auth = allow from rfl,show (invoke allow).inv.ops = [payment.op] from rfl,ok]
  rfl

end CoverPayment
