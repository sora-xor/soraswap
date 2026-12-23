/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralStep

/-! Ordered host requests, state changes, transfer packets and returns.
Binding initializes four counters. A split credits the direct member
first and then the stored parent with the exact residual. -/
namespace SoraSwap.CodeReferralSpec
open CodeReferralMachine

def key (i : Nat) (who : Cell := .member) : Cell := .key i (.encoded 9 who)

def fixed (i : Nat) : Cell := .field (.lit i)

def value (i : Nat) (who : Cell := .member) : Cell := .field (key i who)

def success (log : List Event) (out : List Cell := [.raw 0]) : Result :=
  ⟨.returned out,log⟩

def abort (log : List Event) (code : Nat) : Result :=
  ⟨.aborted 2 code,log ++ [.publish (.lit 2)]⟩

def equal (a b : Cell) : List Event := [.publish a,.publish b,.test 0x5f b a]

def pay (a b q : Cell) : List Event :=
  let args := [a,b,fixed 3,q,Cell.raw 0]
  args.map Event.publish ++ [.payment 1703 44 args]

def positive (q : Cell) := Event.test 0x1014e q (.lit 1)

def validate : List Event :=
  [positive .threshold,.test 0x1010f .direct (.lit 25),.test 0x1010d .direct (.lit 26),
   .test 0x1010f .upstream (.lit 25),.test 0x1010d .upstream (.lit 26),
   .test 0x1010a (.addI .direct .upstream) (.lit 26)]

def installed : List Event :=
  [.write (.lit 3) (.encoded 4 .asset),.write (.lit 6) (.encoded 7 .treasury),
   .write (.lit 21) (.encoded 18 .threshold),.write (.lit 11) (.encoded 12 .direct),
   .write (.lit 27) (.encoded 12 .upstream)]

def init : Init → Result
  | .zero => abort (validate.take 1) 1
  | .directLow => abort (validate.take 2) 2
  | .directHigh => abort (validate.take 3) 2
  | .parentLow => abort (validate.take 4) 3
  | .parentHigh => abort (validate.take 5) 3
  | .total => abort validate 4
  | .valid => success (validate ++ installed)

def reset : List Event :=
  [.write (key 17) (.encoded 18 (.lit 1)),.write (key 19) (.encoded 18 (.lit 1)),
   .write (key 22) (.encoded 18 (.lit 1)),.write (key 23) (.encoded 12 (.lit 25))]

def registered (linked : Bool) : List Event :=
  [.write (key 20) (.encoded 7 .authority)] ++
    (if linked then [.write (key 10) (.encoded 9 .parent)] else []) ++ reset

def existing := Event.lookup (key 20)

def parent : Link → Result
  | .same => abort (equal .member .parent) 7
  | .absent => abort (equal .member .parent ++ [.lookup (key 20 .parent)]) 5
  | .duplicate => abort (equal .member .parent ++ [.lookup (key 20 .parent),existing]) 6
  | .valid => success (equal .member .parent ++ [.lookup (key 20 .parent),existing] ++ registered true)

def places (d : Bool) : Cell := if d then .scale (fixed 3) else .lit 16

def portion (d : Bool) : Cell := .share .qty (.decimal (fixed 11)) (places d)

def residual (d : Bool) : Cell := .rest .qty (portion d)

def credit (who q : Cell) (paid : Bool) : List Event :=
  [positive q] ++ if paid then
    [.lookup (key 17 who),.write (key 17 who) (.encoded 18 (.addQ (value 17 who) q)),
     .lookup (key 19 who),.write (key 19 who) (.encoded 18 (.addQ (value 19 who) q))]
  else []

def rewards (d : Bool) : Shares → List Event
  | .solo => credit .member .qty true
  | .split a b => [.lookup (.lit 11),.publish (fixed 11)] ++
      credit .member (portion d) a ++ credit (value 10) (residual d) b

def query : List Event :=
  [existing,positive .qty,.lookup (.lit 3),.publish (fixed 3),.definition (fixed 3)]

def precision (d : Bool) :=
  query ++ [.explicit (fixed 3),.test 0x1014a (.rounded .qty (places d)) .qty]

def deposit (d : Bool) :=
  precision d ++ [.lookup (.lit 6),.lookup (.lit 3),positive .qty] ++ equal .authority (fixed 6)

def accrue : Accrual → Result
  | .absent => abort [existing] 5
  | .zero => abort [existing,positive .qty] 8
  | .missing => abort query 12
  | .bad d => abort (precision d) 13
  | .self d => abort (deposit d) 14
  | .paid d shares =>
    success (deposit d ++ pay .authority (fixed 6) .qty ++ [.lookup (key 10)] ++ rewards d shares)

def owner := [existing,existing] ++ equal .authority (value 20)

def pending := owner ++ [.lookup (key 17),positive (value 17)]

def enough := pending ++ [.lookup (.lit 21),.test 0x1014f (value 17) (fixed 21)]

def withdraw := enough ++ [.lookup (.lit 6),.lookup (.lit 3),positive (value 17)] ++
  equal (fixed 6) .authority

def cleared : List Event :=
  [.write (key 17) (.encoded 18 (.lit 1)),.lookup (key 22),
   .write (key 22) (.encoded 18 (.addQ (value 22) (value 17))),.lookup (key 23),
   .write (key 23) (.encoded 12 (.addI (value 23) (.lit 24)))]

def claim : Claim → Result
  | .absent => abort [existing] 5
  | .wrong => abort owner 9
  | .zero => abort pending 10
  | .below => abort enough 11
  | .self => abort withdraw 14
  | .paid => success (withdraw ++ pay (fixed 6) .authority (value 17) ++ cleared)

def flag (b : Bool) : Cell := if b then .lit 24 else .lit 25

def fields (who : Cell) := [17,19,22,23].map fun i => Event.lookup (key i who)

def counters (who : Cell) (b : Bool) : List Cell :=
  if b then [value 17 who,value 19 who,value 22 who,value 23 who]
  else [.lit 1,.lit 1,.lit 1,.lit 25]

def mirror (b p : Bool) :=
  success ([existing,.lookup (key 10)] ++ (if p then fields (value 10) else []) ++
    [.lookup (.lit 21),.lookup (.lit 11),.lookup (.lit 27)] ++ fields .member)
    ([flag b,fixed 21,fixed 11,fixed 27] ++ counters .member b ++ [flag p] ++ counters (value 10) p)

def spec : Path → Result
  | .init e => init e
  | .bind b => if b then abort [existing] 6 else success ([existing] ++ registered false)
  | .parent p => parent p
  | .accrue a => accrue a
  | .claim c => claim c
  | .config => success ([3,6,21,11,27].map fun i => .lookup (.lit i)) ([3,6,21,11,27].map fixed)
  | .main => success [] [.lit 24]
  | .mirror b p => mirror b p

def paths : List Path :=
  [.main,.config,.init .zero,
   .init .directLow,.init .directHigh,.init .parentLow,
   .init .parentHigh,.init .total,.init .valid,
   .bind false,.bind true,.parent .same,
   .parent .absent,.parent .duplicate,.parent .valid,
   .claim .absent,.claim .wrong,.claim .zero,
   .claim .below,.claim .self,.claim .paid,
   .accrue .absent,.accrue .zero,.accrue .missing,
   .accrue (.bad false),.accrue (.self false),.accrue (.paid false .solo),
   .mirror false false,.accrue (.paid false (.split false false)),.accrue (.paid false (.split false true)),
   .mirror false true,.accrue (.paid false (.split true false)),.accrue (.paid false (.split true true)),
   .accrue (.bad true),.accrue (.self true),.accrue (.paid true .solo),
   .mirror true false,.accrue (.paid true (.split false false)),.accrue (.paid true (.split false true)),
   .mirror true true,.accrue (.paid true (.split true false)),.accrue (.paid true (.split true true))]

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

end SoraSwap.CodeReferralSpec
