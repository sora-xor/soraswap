/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverSpec

/-! The decision tree associates comparisons with domain predicates.
Each leaf must account for every host question in the actual transcript.
Tests are identified by PC. The trace theorem fixes the opcode, operand
trees and modes at those PCs. -/
namespace SoraSwap.CodeCoverQuestions
open CodeCoverMachine
open CodeCoverSpec (spec)

inductive Subject where
  | fund | withdraw | register | route | push | move | pay | close | balance | ownerCheck | existsCheck
  deriving DecidableEq, Repr

def Subject.frame : Subject → Frame
  | .fund => .root .fund
  | .withdraw => .root .withdraw
  | .register => .root .register
  | .route => .root .route
  | .push => .root .push
  | .move => .move
  | .pay => .pay
  | .close => .close
  | .balance => .balance
  | .ownerCheck => .ownerCheck
  | .existsCheck => .existsCheck

inductive Question where
  | fixed | stored | owner | self | found | explicit
  | selling | running | backlog | configured | fresh | lower | bounds
  | width | payout | precision | notional | minTerm | maxTerm | duration
  | inTerm | required | cap | premium | space | backed | possible
  | covered | positiveIndex | inRange | matches | shift | claimable | unpaid
  | positivePayout | policyOwner | funded | elapsed | positive | surplus
  deriving DecidableEq, Repr

def ask (m : Subject) : Event → Option Question
  | .lookup (.key 5 _) => if m = .existsCheck then some .stored else some .fixed
  | .lookup _ => some .fixed
  | .definition _ => some .found
  | .explicit _ => some .explicit
  | .test 19 .. => some .owner
  | .test 2019 .. => some .self
  | .test 1263 .. => some .positive
  | .test 5544 .. => some .selling
  | .test 5560 .. => some .running
  | .test 5582 .. => some .backlog
  | .test 5599 .. => some .configured
  | .test 5615 .. => some .fresh
  | .test 5625 .. => some .lower
  | .test 6588 .. => some .bounds
  | .test 5666 .. => some .width
  | .test 5682 .. => some .payout
  | .test 5731 .. => some .precision
  | .test 5741 .. => some .notional
  | .test 5757 .. => some .minTerm
  | .test 6601 .. => some .maxTerm
  | .test 5776 .. => some .duration
  | .test 6606 .. => some .inTerm
  | .test 5795 .. => some .required
  | .test 6611 .. => some .cap
  | .test 5849 .. => some .premium
  | .test 5865 .. => some .space
  | .test 5890 .. => some .backed
  | .test 5928 .. => some .possible
  | .test 202 .. => some .covered
  | .test 263 .. => some .positiveIndex
  | .test 452 .. => some .inRange
  | .test 488 .. => some .matches
  | .test 280 .. => some .shift
  | .test 2570 .. => some .claimable
  | .test 2611 .. => some .unpaid
  | .test 2652 .. => some .positivePayout
  | .test 6823 .. => some .policyOwner
  | .test 6865 .. => some .claimable
  | .test 6912 .. => some .funded
  | .test 4320 .. => some .claimable
  | .test 4372 .. => some .elapsed
  | .test 7203 .. => some .positive
  | .test 7231 .. => some .surplus
  | _ => none

inductive Tree where
  | leaf (path : Path)
  | ask (q : Question) (yes no : Tree)

def chain : List (Question × Path) → Tree → Tree
  | [],t => t
  | (q,p)::rest,t => .ask q (chain rest t) (.leaf p)

def withdraw : Tree :=
  chain [(.positive,.withdraw .zero),(.surplus,.withdraw .cash)]
    (.leaf (.withdraw .send))

def push : Tree :=
  chain [(.claimable,.push .status),(.elapsed,.push .delay)]
    (.leaf (.push .pay))

def route : Tree :=
  chain [(.policyOwner,.route .owner),(.claimable,.route .status),(.funded,.route .cash)]
    (.leaf (.route .pay))

def pay : Tree :=
  chain [(.claimable,.pay .status),(.unpaid,.pay .paid),(.positivePayout,.pay .zero)]
    (.leaf (.pay .send))

def close : Tree :=
  chain [(.covered,.close .reserve),(.positiveIndex,.close .zero),(.inRange,.close .high),
         (.matches,.close .corrupt),(.shift,.close .last)]
    (.leaf (.close .swap))

def price (b : Bool) : Tree :=
  chain [(.precision,.pricing b .precision),(.notional,.pricing b .notional),(.minTerm,.pricing b .short),
         (.maxTerm,.pricing b .long),(.duration,.pricing b .duration),(.inTerm,.pricing b .late),
         (.required,.pricing b .few),(.cap,.pricing b .many),(.premium,.pricing b .premium),
         (.space,.pricing b .limit),(.backed,.pricing b .uncovered),(.possible,.pricing b .insufficient)]
    (.leaf (.pricing b .sold))

def sale : Tree :=
  chain [(.selling,.opening .withdrawal),(.running,.opening .safeMode),(.backlog,.opening .backlog),
         (.configured,.opening .unconfigured),(.fresh,.opening .stale),(.lower,.opening .negative),
         (.bounds,.opening .reversed),(.width,.opening .width),(.payout,.opening .payout),
         (.found,.opening .missing)]
    (.ask .explicit (price true) (price false))

def tree : Subject → Tree
  | .fund => .ask .positive (.leaf (.fund true)) (.leaf (.fund false))
  | .move => .ask .self (.leaf (.move true)) (.leaf (.move false))
  | .ownerCheck => .ask .owner (.leaf (.ownerCheck true)) (.leaf (.ownerCheck false))
  | .existsCheck => .ask .stored (.leaf (.existsCheck true)) (.leaf (.existsCheck false))
  | .balance => .leaf .balance
  | .register => sale
  | .withdraw => withdraw
  | .route => route
  | .push => push
  | .pay => pay
  | .close => close

abbrev Checks := List (Question × Bool)
abbrev Answers := Question → Bool

def choose (f : Answers) : Tree → Path
  | .leaf p => p
  | .ask q a b => if f q then choose f a else choose f b

def included (m : Subject) (seen : Checks) (p : Path) (v : Event) :=
  match ask m v,answer p v with
  | none,none =>
    match v with
    | .call .. | .publish _ | .payment .. | .write .. | .cash .. => true
    | _ => false
  | some q,some b => seen.contains (q,b)
  | _,_ => false

def check (m : Subject) (seen : Checks) : Tree → Bool
  | .leaf p => p.frame == m.frame && (spec p).log.all (included m seen p)
  | .ask q a b => check m ((q,true)::seen) a && check m ((q,false)::seen) b

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem checked (m : Subject) : check m [(.fixed,true)] (tree m) = true := by
  cases m <;> decide +kernel

end SoraSwap.CodeCoverQuestions
