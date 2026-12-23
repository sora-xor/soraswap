/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaStep

/-!
Expected host traces. Market keys derived from RedemptionMarket are
distinct from argument market keys. A failed guard cuts its trace
before the first effect, publishes RwaError and supplies the case code.
-/
namespace SoraSwap.CodeRwaSpec
open CodeRwaMachine

def market (i : Nat) : Cell := .key i (.encoded 1 .market)
def ticket (i : Nat) : Cell := .key i (.encoded 1 .rid)
def bound (i : Nat) : Cell := .key i (.encoded 1 (.field 30))

def transfer (pc : Nat) (src dst asset units : Cell) : List Event :=
  let args := [src,dst,asset,units,Cell.raw 0]
  args.map Event.publish ++ [.payment pc 0x2c args]

def controller (atMarket : Nat → Cell) : List Event :=
  [.lookup (atMarket 2),.lookup (atMarket 2),.publish (.field 2),.publish .authority,
    .test 0x5f .authority (.field 2)]

def issue : List Event :=
  [.lookup (market 2),.test 0x1012b .price (.lit 22),.test 0x1014e .total (.lit 23),
   .write (market 2) (.encoded 3 .authority),.write (market 24) (.encoded 15 .share),
   .write (market 25) (.encoded 15 .nav),.write (market 26) (.encoded 27 .price),
   .write (market 28) (.encoded 17 .total),.write (market 18) (.encoded 17 (.lit 23)),
   .write (market 29) (.encoded 11 (.lit 12))]

def report : List Event :=
  controller market ++
  [.test 0x1012b .price (.lit 22),.test 0x1010f .status (.lit 12),
   .test 0x1010d .status (.lit 19),.lookup (market 18),.test 0x1014f .total (.field 18),
   .write (market 26) (.encoded 27 .price),.write (market 28) (.encoded 17 .total),
   .write (market 29) (.encoded 11 .status)]

def window : List Event :=
  controller market ++
  [.test 0x1010f .period (.lit 12),.test 0x1010d .period (.lit 47),
   .write (market 46) (.encoded 11 .period)]

def request (scale explicit : Bool) : List Event :=
  let payout := Cell.payout (if scale then .scale else .lit 45)
  let slots := if explicit then Cell.field 46 else .lit 54
  [.lookup (market 2),.lookup (market 29),.test 0x1010a (.field 29) (.lit 12),
   .lookup (ticket 13),.test 0x1014e .qty (.lit 23),.lookup (market 18),.lookup (market 28),
   .test 0x1014d (.field 18) (.field 28),.test 0x1014d .qty (.calc 0x10144 (.field 28) (.field 18)),
   .lookup (market 24),.lookup (market 25),.lookup (market 26),.publish (.field 25),
   .definition (.field 25),.test 0x1014e payout (.lit 23)] ++
  transfer 1586 .authority .subject (.field 24) .qty ++
  [.write (market 18) (.encoded 17 (.calc 0x10143 (.field 18) .qty)),
   .write (ticket 13) (.encoded 3 .authority),.write (ticket 30) (.encoded 1 .market),
   .write (ticket 14) (.encoded 15 (.field 24)),.write (ticket 16) (.encoded 17 .qty),
   .write (ticket 33) (.encoded 27 (.field 26)),.write (ticket 31) (.encoded 17 payout),
   .lookup (market 46),.write (ticket 34) (.encoded 11 (.calc 0x10105 .slot slots)),
   .write (ticket 10) (.encoded 11 (.lit 12))]

def locate : List Event := [.lookup (ticket 13),.lookup (ticket 30),.lookup (ticket 30)]

def deduct (i : Nat) : Event :=
  .write (bound i) (.encoded 17 (.calc 0x10144 (.field i) (.field 16)))

def settle : List Event :=
  locate ++ controller bound ++
  [.lookup (ticket 10),.test 0x1010a (.field 10) (.lit 12),.lookup (ticket 34),
   .test 0x1010d .slot (.field 34),.lookup (ticket 16),.lookup (bound 28),.lookup (bound 18),
   .test 0x1014f (.field 28) (.field 18),.test 0x1014f (.field 18) (.field 16),
   .lookup (ticket 13),.lookup (bound 25),.lookup (ticket 14),.lookup (ticket 31)] ++
  transfer 2633 .authority (.field 13) (.field 25) (.field 31) ++
  transfer 2661 .subject .authority (.field 14) (.field 16) ++
  [deduct 28,deduct 18,.write (ticket 10) (.encoded 11 (.lit 52))]

def cancel : List Event :=
  locate ++
  [.lookup (ticket 10),.test 0x1010a (.field 10) (.lit 12),.lookup (ticket 13),
   .publish (.field 13),.publish .authority,.test 0x5f .authority (.field 13),
   .lookup (ticket 14),.lookup (ticket 16),.lookup (bound 18),.test 0x1014f (.field 18) (.field 16)] ++
  transfer 370 .subject (.field 13) (.field 14) (.field 16) ++
  [deduct 18,.write (ticket 10) (.encoded 11 (.lit 19))]

def success (log : List Event) : Result := ⟨.returned (.raw 0),log⟩

def abort (log : List Event) (n code : Nat) : Result :=
  ⟨.aborted 4 code,log.take n ++ [.publish (.lit 4)]⟩

def spec : Path → Result
  | .issue .taken => abort issue 1 3
  | .issue .price => abort issue 2 4
  | .issue .supply => abort issue 3 5
  | .issue .ok => success issue
  | .report .missing => abort report 1 1
  | .report .controller => abort report 5 2
  | .report .price => abort report 6 4
  | .report .low => abort report 7 6
  | .report .high => abort report 8 6
  | .report .noReserve => abort report 9 12
  | .report .short => abort report 10 13
  | .report .ok => success report
  | .window .missing => abort window 1 1
  | .window .controller => abort window 5 2
  | .window .low => abort window 6 16
  | .window .high => abort window 7 16
  | .window .ok => success window
  | .request .missing => abort (request true false) 1 1
  | .request .inactive => abort (request true false) 3 7
  | .request .duplicate => abort (request true false) 4 8
  | .request .zero => abort (request true false) 5 5
  | .request .noReserve => abort (request true false) 6 12
  | .request .depleted => abort (request true false) 8 13
  | .request .short => abort (request true false) 9 13
  | .request .noShare => abort (request true false) 10 12
  | .request .noNav => abort (request true false) 11 12
  | .request .noPrice => abort (request true false) 12 12
  | .request .noDefinition => abort (request true false) 14 12
  | .request (.dust b) => abort (request b false) 15 14
  | .request (.ok b d) => success (request b d)
  | .settle .missing => abort settle 1 9
  | .settle .unbound => abort settle 2 9
  | .settle .noMarket => abort settle 4 1
  | .settle .controller => abort settle 8 2
  | .settle .closed => abort settle 10 10
  | .settle .expired => abort settle 12 15
  | .settle .noReserve => abort settle 15 12
  | .settle .depleted => abort settle 16 13
  | .settle .short => abort settle 17 13
  | .settle .noNav => abort settle 19 12
  | .settle .noShare => abort settle 20 12
  | .settle .noPayout => abort settle 21 12
  | .settle .ok => ⟨.returned (.field 31),settle⟩
  | .cancel .missing => abort cancel 1 9
  | .cancel .unbound => abort cancel 2 9
  | .cancel .closed => abort cancel 5 10
  | .cancel .owner => abort cancel 9 11
  | .cancel .noShare => abort cancel 10 12
  | .cancel .noUnits => abort cancel 11 12
  | .cancel .noReserve => abort cancel 12 12
  | .cancel .short => abort cancel 13 13
  | .cancel .ok => success cancel

def paths : List Path :=
  [.issue .taken,.issue .price,.issue .supply,.issue .ok,
   .report .missing,.report .controller,.report .price,.report .low,
   .report .high,.report .noReserve,.report .short,.report .ok,
   .window .missing,.window .controller,.window .low,.window .high,
   .window .ok,.request .missing,.request .inactive,.request .duplicate,
   .request .zero,.request .noReserve,.request .depleted,.request .short,
   .request .noShare,.request .noNav,.request .noPrice,.request .noDefinition,
   .request (.dust false),.request (.dust true),.request (.ok false false),.request (.ok false true),
   .request (.ok true false),.request (.ok true true),.settle .missing,.settle .unbound,
   .settle .noMarket,.settle .controller,.settle .closed,.settle .expired,
   .settle .noReserve,.settle .depleted,.settle .short,.settle .noNav,
   .settle .noShare,.settle .noPayout,.settle .ok,.cancel .missing,
   .cancel .unbound,.cancel .closed,.cancel .owner,.cancel .noShare,
   .cancel .noUnits,.cancel .noReserve,.cancel .short,.cancel .ok]

set_option maxRecDepth 8192 in
theorem exhaustive (p : Path) : p ∈ paths := by
  cases p with
  | issue r => cases r <;> decide
  | report r => cases r <;> decide
  | window r => cases r <;> decide
  | request r => cases r <;> (try cases ‹Bool›) <;> (try cases ‹Bool›) <;> decide
  | settle r => cases r <;> decide
  | cancel r => cases r <;> decide

end SoraSwap.CodeRwaSpec
