/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalFrame
import SoraSwap.IdentifierSamples

/-! Synthetic direct asset calls with two distinct accounts. All identity
and amount lookups start at the caller's post-publication registers. -/
namespace SoraSwap.CodeC10PrincipalChecks
open CodeC10PrincipalFrame (Frame issue decoder)
open CodeC10PrincipalValue (Context)
open CodeC10GuestQueue (Window)
open CodeC10HostFrame (Word Bank Decoder decode)
open CodeC10ArgumentHeap (copy)
open IdentifierFrame (envelope)
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 512

def coin : Identifier.Id :=
  .asset [0,17,34,51,68,85,70,119,136,153,170,187,204,221,238,255]
def user (u : UInt8) := Identifier.Id.account ([4,1] ++ List.replicate 48 u)
def ctx : Context 2 :=
  ⟨IdentifierSamples.profile,369,
   fun s => if s = Identifier.text 369 (user 17) then some 0 else
            if s = Identifier.text 369 (user 18) then some 1 else none,
   fun s => if s = Identifier.text 369 coin then some 7 else none⟩

def amount := NumericFrame.envelope ⟨.quantity,25,2⟩
def stop := 0x110000 + amount.length
def fixture : Frame :=
  let m := copy (copy (fun _ => 0) 0x200000 (envelope coin)) 0x200100 (envelope (user 17))
  let m := copy (copy m 0x200200 (envelope (user 18))) 0x200300 CodeC10PrincipalValue.sale
  let m := copy m 0x200400 (envelope (.domain "soraswap" "universal"))
  let f := CodeC10MemoryView.fresh ⟨⟨0x30ff00,0x310000⟩,⟨0,0⟩,⟨0x100000,0x100008⟩,1⟩
  ⟨⟨"fixture",128,0,128⟩,stop,⟨0x310000,[],[]⟩,⟨[f],copy m 0x110000 amount⟩⟩

private def window (id : Nat) (a b c d e : Word) : Window :=
  ⟨id,fun i => match i with
    | 10 => a
    | 11 => b
    | 12 => c
    | 13 => d
    | 14 => e
    | _ => 0⟩

private def registration := window 0x20 0x200000 0x200300 29 1 0x200400
private def mint := window 0x22 0x200100 0x200000 0x110000 0 0
private def burn := window 0x23 0x200200 0x200000 0x110000 0 0
def move (scope : Word) := window 0x2c 0x200100 0x200200 0x200000 0x110000 scope

-- Reduce each wire lookup before selecting its public account index.
-- I105 uniqueness distinguishes the two spellings without recomputing them.
private def auth (f : String → Option (Fin 2)) : Context 2 := {ctx with account := f}

private theorem first (f : String → Option (Fin 2)) :
    CodeC10PrincipalValue.read (auth f) fixture.file stop [] fixture.space 0x200100 =
    (do return .account (← f (Identifier.text 369 (user 17)))) := by rfl

private theorem second (f : String → Option (Fin 2)) :
    CodeC10PrincipalValue.read (auth f) fixture.file stop [] fixture.space 0x200200 =
    (do return .account (← f (Identifier.text 369 (user 18)))) := by rfl

private theorem source (b : Bank) : (decoder ctx fixture b).account 0x200100 = some 0 := by
  have resolved : ctx.account (Identifier.text 369 (user 17)) = some 0 := by
    simp only [ctx, ↓reduceIte]
  have read := first ctx.account
  rw [resolved] at read
  unfold Decoder.account
  rw [show (decoder ctx fixture b).read 0x200100 = _ from read]
  rfl

private theorem destination (b : Bank) : (decoder ctx fixture b).account 0x200200 = some 1 := by
  have distinct : Identifier.text 369 (user 18) ≠ Identifier.text 369 (user 17) := by
    intro h
    have bad := I105.unique (a := [4,1] ++ List.replicate 48 18)
      (b := [4,1] ++ List.replicate 48 17) (d := 369) (e := 369) (by decide) (by decide) h
    exact (by decide : _ ≠ _) bad.2
  have resolved : ctx.account (Identifier.text 369 (user 18)) = some 1 := by
    simp only [ctx, distinct, ↓reduceIte]
  have read := second ctx.account
  rw [resolved] at read
  unfold Decoder.account
  rw [show (decoder ctx fixture b).read 0x200200 = _ from read]
  rfl

theorem minted : issue ctx fixture mint = some ⟨⟨7,.mint 0 (25*10^26)⟩,none,none⟩ := by
  simp only [issue,decode,mint,window,source]
  rfl

theorem registered : issue ctx fixture registration =
    some ⟨⟨7,.registerOnce⟩,some "soraswap.universal",none⟩ := by rfl

theorem burned : issue ctx fixture burn = some ⟨⟨7,.burn 1 (25*10^26)⟩,none,none⟩ := by
  simp only [issue,decode,burn,window,destination]
  rfl

theorem transferred : issue ctx fixture (move 0) =
    some ⟨⟨7,.transfer 0 1 (25*10^26)⟩,none,none⟩ := by
  simp only [issue,decode,move,window,source,destination]
  rfl

private def marked (a : Nat) : Frame :=
  {fixture with target := ⟨0x310000,[⟨a,a+1⟩],[]⟩}

private def tagged : Frame := {fixture with target := ⟨0x310000,[],[14]⟩}

-- The implicit probe of r12 = 29 reaches address 67 through its
-- seven-byte header, even though this input is a scalar.
theorem visibility :
    (issue ctx (marked (stop-1)) mint).isNone ∧
    (decoder ctx (marked stop) mint.regs).amount 0x110000 = some (25*10^26) ∧
    (issue ctx tagged (move 0)).isNone ∧
    CodeC10HostFrame.visible (decoder ctx tagged burn.regs) burn.id ∧
    (issue ctx (marked 67) registration).isNone := by decide +kernel

theorem rejection :
    ((decoder ctx {fixture with heap := stop-1} burn.regs).read 0x110000).isNone ∧
    (issue ctx fixture (window 0x22 0x200000 0x200100 0x110000 0 0)).isNone := by decide +kernel

theorem wrongScope : issue ctx fixture (move 0x200400) = none := by
  simp only [issue,decode,move,window,source,destination]
  rfl

end SoraSwap.CodeC10PrincipalChecks
