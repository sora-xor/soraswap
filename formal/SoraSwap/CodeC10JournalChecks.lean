/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestConfidentiality

/-! Synthetic two-account queue and guest journal. No deployment state,
real credentials or transaction signatures are involved. -/
namespace SoraSwap.CodeC10JournalChecks
open CodeC10GuestQueue (Window Settings replay)
open CodeC10GuestLedger (settle commit)
open CodeC10HostFrame (Word)
open CodeC10GuestTree (Weave)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def decoder : CodeC10HostFrame.Decoder 2 :=
  ⟨fun i => decide (10 ≤ i ∧ i ≤ 14),fun h => match h.toNat with
    | 1 => some (.asset 7)
    | 2 => some (.account 0)
    | 3 => some (.account 1)
    | 4 => some (.amount 10)
    | 5 => some (.amount 4)
    | 6 => some (.amount 1)
    | 7 => some (.blob "SALE")
    | 8 => some (.domain "soraswap")
    | 9 => some (.dataspace 1)
    | _ => none⟩

def config : Settings 2 := ⟨decoder,⟨17,some ⟨21,11⟩,some 2⟩⟩
def fees : CodeC10HostQueue.Pricing 2 :=
  ⟨fun instr => match instr with
    | .register .. => some 1
    | .mint .. => some 2
    | .move .. => some 3
    | .burn .. => some 4
    | _ => none,
    fun _ => some 8,⟨5,360⟩⟩
def queue : CodeC10HostQueue.State 2 := ⟨CodeC10Queue.empty,⟨⟨0,0⟩,false⟩⟩
def initial : Ledger.State 2 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def catalog : Option CodeC10Queue.Catalog := some fun _ => none

def frame (id : Nat) (a b c d e : Word) : Window :=
  ⟨id,fun i => match i with
    | 10 => a
    | 11 => b
    | 12 => c
    | 13 => d
    | 14 => e
    | _ => 0⟩

def register := frame 0x20 1 7 29 1 8
def mint := frame 0x22 2 1 4 0 0
def move := frame 0x2c 2 3 1 5 0
def burn := frame 0x23 3 1 6 0 0
def batch := [register,mint,move,burn]

def pay (xs : List Window) :=
  settle catalog fees (fun _ _ => true) queue initial xs (List.replicate xs.length config)

example : ((pay batch).map fun t =>
    (t.ledger.balance 7 0,t.ledger.balance 7 1,t.ledger.supply 7,t.charges,
      t.queued.queued.items.map fun e => e.origin.authority)) =
    some (6,3,9,[1,2,3,4],[21,21,21,21]) := by decide +kernel

example : (commit queue initial (pay batch)).2.policy 7 = .closed := by decide +kernel

-- The host queue alone can accept a second mint. The one-shot issuance
-- rule in the ledger rejects the entire batch, restoring the previous state.
example : (replay catalog fees queue (batch ++ [mint]) (List.replicate 5 config)).isSome = true ∧
    (pay (batch ++ [mint])).isSome = false ∧
    (commit queue initial (pay (batch ++ [mint]))).1.queued.items.length = 0 ∧
    (commit queue initial (pay (batch ++ [mint]))).2.policy 7 = .absent := by decide +kernel

example : (pay [register,mint,burn,move]).isSome = false ∧
    (pay [register,register]).isSome = false ∧
    (pay [register,mint,frame 0x2c 2 3 1 5 9]).isSome = false := by decide +kernel

example : (replay catalog fees queue batch (List.replicate 3 config)).isSome = false ∧
    (replay catalog fees queue batch (List.replicate 5 config)).isSome = false ∧
    (replay catalog {fees with limit := ⟨4,287⟩} queue batch (List.replicate 4 config)).isSome =
      false := by decide +kernel

example {files bundle table} {j : Invocation} {v : Occurrence} :
    ¬ Weave files bundle table j [v] [] [] := by intro h; cases h

example {files bundle table} {j k : Invocation} {ps} :
    ¬ Weave files bundle table j [] [.node k []] ps := by intro h; cases h

open CodeC10GuestConfidentiality (Access interpreted sent)
open CodeC10HostFrame (Value decode)

-- The sender is shadowed by the active contract. The null scope handle
-- is never read, regardless of the value the resolver assigns to it.
private def privateConfig (sender : Nat) (hidden : Option (Value 2)) : Settings 2 :=
  ⟨{decoder with read := fun h => if h = 0 then hidden else decoder.read h},
    {config.origin with sender := sender}⟩

example (sender : Nat) (hidden : Option (Value 2)) :
    let other := privateConfig sender hidden
    decode config.decoder move.id move.regs = decode other.decoder move.id move.regs ∧
    CodeC10GuestQueue.send catalog fees queue move config =
      CodeC10GuestQueue.send catalog fees queue move other := by
  have same : Access move config (privateConfig sender hidden) := by
    refine ⟨fun _ _ => rfl,?_,rfl⟩
    intro i hit
    change i ∈ [10,11,12,13] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> rfl
  exact ⟨interpreted same,sent same⟩

example : (decode decoder move.id move.regs).isSome = true ∧
    (decode {decoder with read := fun h => if h = 5 then none else decoder.read h}
      move.id move.regs).isSome = false := by decide +kernel

end SoraSwap.CodeC10JournalChecks
