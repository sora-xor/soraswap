/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowStep

/-!
The constructor stores its account argument, then requests a grant to
the initializer's authority. Check the exact permission and recipient.
No public writer has this entry PC. Deployment and grant admission are
host responsibilities.
-/
namespace SoraSwap.CodeEscrowInit
open CodeImage (File text header)
open CodeEscrowMachine (State Cell Event initial restored step)
open CodeHeader (part)
open CodeBinding (Within kind size start data contents payload)
open CodeRouteRecord (callable)
open CodeFillBlocks (slice)
open NoritoChecksum (read crc)
open CodePolicy (Loaded)

def words : List Nat :=
  [0x201f1fd0,0x311f0c08,0x311f1710,0x311f1818,0x201b0a00,0x30181b00,
   0x311f1820,0x340a000f,0x200b1f20,0x200c0001,0x62010035,0x200b0a00,
   0x340a0016,0x60000051,0x600000a4,0x20180a00,0x200a1800,0x340b001e,
   0x600000e0,0x200c0a00,0x200a0b00,0x600000e0,0x200b0a00,0x200a0c00,
   0x60000034,0x20160000,0x301d1f08,0x311d1600,0x200a1d00,0x350b0001,
   0x30171f10,0x30181f18,0x201f1f30,0x48000100]

def permission := "{\"name\":\"CanExecuteTrigger\",\"payload\":{\"trigger\":\"soraswap_escrow_settle\"}}"

def literal (f : File) :=
  Within f 30 ∧ kind f 30 = 0 ∧ size f 30 = 117 ∧
    part f.raw (start f 30) 7 = 0x75000000010400 ∧
    part f.raw (data f 30) 23 = 0x19673f1388a8447e3fc9d88c724a40db00003054524e ∧
    part f.raw (data f 30 + 23) 8 = 77 ∧ part f.raw (data f 30 + 39) 1 = 2 ∧
    part f.raw (data f 30 + 31) 8 = (crc (contents f 30)).toNat ∧
    part f.raw (data f 30 + 117) 32 = read (PayloadHash.signing (payload f 30)) ∧
    contents f 30 = 76 :: 75 :: permission.toUTF8.data.toList

instance (f : File) : Decidable (literal f) := by unfold literal; infer_instance

def checkFile (f : File) :=
  decide (("hajimari",4772) ∈ CodeHeader.entries (header f)) &&
    callable f ⟨1193,48,1,1⟩ [[5,7]] [[6]] &&
    decide (1227 ≤ (text f).size) && decide (slice f 1193 34 = words) && decide (literal f)

/-- Reuse the ABI's one-input, one-output frame. Here the symbolic
account cell denotes the constructor argument. -/
def entry : State :=
  {initial .cancel with pc := 1193,mem := fun i => if i = 640 then .taker else .missing}

structure Execution where
  state : State
  grant : Option (Cell × Cell)

def advance (x : Execution) (w : Nat) : Option Execution := do
  let s := x.state
  if w = 0x60000034 then
    guard (s.pc = 1217 ∧ x.grant = none)
    return ⟨{s with pc := s.pc+1},some (s.reg 10,s.reg 11)⟩
  return ⟨← step (fun _ => none) s w,x.grant⟩

def run (program : List Nat) : Option (List Event × Cell × Cell) := do
  guard (program.getLast? = some 0x48000100)
  let x ← program.dropLast.foldlM advance ⟨entry,none⟩
  let s := x.state
  guard (s.pc = 1226 ∧ restored .cancel s ∧ s.mem 704 = .raw 0)
  return (s.events.reverse,← x.grant)

def trace (f : File) : Option (List Event) := do
  let (log,user,right) ← run (slice f 1193 34)
  guard (user = .authority ∧ right = .lit 30)
  return log

def events : List Event :=
  [.write (.lit 22) (.encoded 15 .taker),.publish .authority,.publish (.lit 30)]

set_option maxRecDepth 16384 in
theorem actual : run words = some (events,.authority,.lit 30) := by decide +kernel

structure Checked (f : File) : Prop where
  root : ("hajimari",4772) ∈ CodeHeader.entries (header f)
  abi : callable f ⟨1193,48,1,1⟩ [[5,7]] [[6]] = true
  bound : 1227 ≤ (text f).size
  code : slice f 1193 34 = words
  right : literal f
  executed : run (slice f 1193 34) = some (events,.authority,.lit 30)
  stored : trace f = some events

theorem checked {f : File} (ok : checkFile f = true) : Checked f := by
  simp only [checkFile,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨root,abi⟩,bound⟩,code⟩,right⟩ := ok
  refine ⟨root,abi,bound,code,right,by rw [code,actual],?_⟩
  rw [trace,code,actual]
  rfl

def scan (x : Loaded) := x.file.owner != CodeEscrowBlocks.owner || checkFile x.file

def Bundle (files : List Loaded) :=
  ∀ x ∈ files, x.file.owner = CodeEscrowBlocks.owner →
    CodeEscrowImage.Checked x ∧ Checked x.file

theorem verified {files : List Loaded} {bundle : List AssetAccess.Entry}
    (covered : CodeEscrowImage.Bundle files bundle)
    (ok : files.all scan = true) : Bundle files := by
  intro x mem name
  have result := List.all_eq_true.mp ok x mem
  exact ⟨covered.all x mem name,checked (by simpa [scan,name] using result)⟩

end SoraSwap.CodeEscrowInit
