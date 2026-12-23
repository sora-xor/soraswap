/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateHistory
import SoraSwap.StateOpening
import SoraSwap.AmountReadExamples

/-! Public test bytes and a synthetic claim. The pre-state is a
    singleton in the latter example. No live user material. -/
namespace SoraSwap.StateExamples
open StateRoot StatePoint StateTree StateOpening
open StateJournal (Event)
open StateReading (Frame)
open StateRecord (Shape)
open ArgumentHash (hex)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

def top : Word :=
  ⟨[25,74,137,97,128,101,112,40,75,249,112,131,100,39,20,43,170,29,220,171,133,63,30,226,
    195,174,103,46,29,168,172,179],by rfl⟩
def sibling : Word :=
  ⟨[72,41,49,223,130,4,88,246,191,41,159,160,232,142,55,242,55,139,62,133,88,194,194,84,
    173,3,117,94,216,121,9,71],by rfl⟩
def zero : Word := ⟨List.replicate 32 0,by simp⟩
def q := utf8 "sc/alpha/Balance"
def p : Proof := ⟨1,q,.found (utf8 "one"),2,[⟨0,zero,sibling⟩]⟩

theorem inclusion : verify top q p = true := by decide +kernel

theorem substitutions :
    verify top q {p with answer := .found (utf8 "two")} = false ∧
    verify top q {p with count := 3} = false ∧
    verify top q {p with steps := [⟨0,top,sibling⟩]} = false ∧
    verify top q {p with steps := [⟨0,zero,sibling⟩,⟨0,zero,sibling⟩]} = false ∧
    verify top q {p with version := 2} = false ∧
    verify top (q ++ [0]) p = false ∧ convert ⟨256,zero,sibling⟩ = none := by
  decide +kernel

def other := utf8 "sc/beta/Balance"
def single : Store := some (.entry other (utf8 "two"))
def ops : List Event :=
  [.get q none,.set q [],.has q true,.len q (some 0),.delete q,.has q false,.payment]

theorem absence :
    StateJournal.accepts (commitment single) (openings single ops) ops = true ∧
    StateJournal.accepts (commitment single) (openings single ops) [.get q (some [])] = false ∧
    StateJournal.accepts (commitment single) [prove q single,prove q single] ops = false ∧
    StateJournal.accepts (commitment single) [] [.set q [],.get q (some [])] = true ∧
    StateJournal.accepts (commitment single) [] [.set q [],.delete q,.get q (some [])] = false ∧
    StateCompare.complete ops (ops.reverse.map some) = false := by
  decide +kernel

def reset : List Event := [.get q (some [17]),.set q [42],.payment]
def conflict : List Event := [.get q (some [17]),.set q [42],.get q (some [42]),.payment]

theorem unambiguous :
    StateCompare.sample reset 0 0 q = some (some [17]) ∧
    StateCompare.sample reset 1 0 q = none ∧
    StateCompare.sample conflict 0 0 q = none ∧
    StateCompare.sample conflict 2 0 q = none ∧
    StateCompare.sample [.get q none,.delete q,.payment] 1 0 q = none ∧
    StateCompare.sample [.has q false,.get q none,.payment] 1 0 q = some none := by
  decide +kernel

theorem schemas :
    (Shape.scalar .integer).digest.val = [57,187,201,105,88,80,164,39,137,206,49,67,48,89,244,
        100,214,4,220,221,199,95,149,135,118,68,40,105,54,153,91,255] ∧
    Shape.pot.digest.val = [196,10,59,82,130,140,92,232,132,223,13,55,83,151,191,20,85,193,36,
        139,107,94,43,159,68,120,245,82,209,136,139,153] ∧
    Shape.position.digest.val = [71,16,121,229,50,93,215,38,34,202,59,179,85,19,206,214,254,
        82,163,135,191,103,129,29,250,87,140,135,213,120,26,193] := by
  decide +kernel

def codec : StateCell.Codec := ⟨⟨fun _ => false,fun _ => false⟩,369⟩
def owner := "cover.policy_manager"
def label := "CoverPolicyPayoutAmount"
def root := "cover.policy_manager.push_claim"
def keyBytes := StateRecord.pack (Shape.scalar .integer).digest
  [NumericFrame.envelope ⟨.integer,5,0⟩]
def path := StateCell.base owner label ++ [47] ++ CanonicalRequest.hex keyBytes
def raw := StateRecord.pack (Shape.scalar .quantity).digest
  [NumericFrame.envelope ⟨.quantity,17,0⟩]
def state : Store := some (.entry path raw)
def claimEvents : List Event := [.get path (some raw),.payment]

def claim (es : List Event) (event : Nat) : Option (Option Nat) := do
  let sig ← AssetSignatures.all.find? fun s => decide (s.root = root)
  let t : AssetIntent.Ticket := ⟨0,⟨[],[],[],[],[],0,[]⟩,owner,owner,"push_claim",sig,[("policy_id","5")]⟩
  let f : Frame := ⟨t,es,[⟨⟨0,label,some (.integer 5)⟩,event⟩]⟩
  if !StateReading.ready codec f then none else
    let ρ := StateReading.resolve codec (fun _ _ _ => none) [f] AmountReadExamples.resolver
    let b ← AssetBinding.bind AssetBindings.all
      ⟨["cover.policy_manager.move_asset#0","cover.policy_manager.pay_claim#0",root],0,.transfer⟩
    AmountRead.value ρ t b 0

/-- Output of scripts/state_point_vectors.rs, including the compiled
    Kotodama map write and Iroha's independently built singleton root. -/
def rustKey := "4e52543000001874b9c5a52de43e37b44335a3c97d3b008700000000000000ee90b9adf1f9498a00" ++
      "7f000000000000004b52563139bbc9695850a42789ce31433059f464d604dcddc75f958776442869" ++
      "36995bff010002540000000011010000002d4e525430000007c039457363b9e1d36bbd31d93dec4a" ++
      "00050000000000000037c1af21852a375f000100000005e722dbf769a853a33330cfa1fb5e5dd56a" ++
      "fa6f23761be9c142669715e0d8d451"
def rustValue := "4e52543000001874b9c5a52de43e37b44335a3c97d3b0088000000000000003f6e2f1b000a4d5100" ++
      "80000000000000004b525631dcb9bcd0307e8f79058c6c6dc24c3b36a1d7050aa625ff70ca9a1706" ++
      "8e28805f010002550000000010010000002e4e5254300000e4769984c81ce0e8b678f2eb06274ee3" ++
      "0006000000000000003b161db5c2fe1d44000100000011005d96b60d899aba652b4ad1f877012e4a" ++
      "082559f1e917df6c20aeebf0f116277d"

theorem physical :
    hex keyBytes = rustKey ∧ hex raw = rustValue ∧
    path = utf8 ("sc/e33429639501730fe767259dd272ed68a47149e30da973c227f155f309068057/CoverPolicyPayoutAmount/" ++ rustKey) ∧
    hex (commitment state).val = "06b8a7d5b6d73248c83a828bc6837f48b16d39c386e6065f2a2d9d5c9d0d714d" := by
  decide +kernel

theorem paid :
    StateJournal.accepts (commitment state) (openings state claimEvents) claimEvents = true ∧
    claim claimEvents 0 = some (some (17 * 10^28)) := by
  decide +kernel

theorem refused :
    claim claimEvents 1 = none ∧ claim claimEvents.reverse 1 = none ∧
    claim [.get path (some (raw ++ [0])),.payment] 0 = none ∧
    claim [.get (path ++ [0]) (some raw),.payment] 0 = none ∧
    claim [.get path (some keyBytes),.payment] 0 = none ∧
    claim [.has path true,.payment] 0 = none := by
  decide +kernel

end SoraSwap.StateExamples
