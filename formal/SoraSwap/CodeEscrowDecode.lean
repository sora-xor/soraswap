/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowGuards

/-!
Only a returned writer can issue a proposal. Accept exactly the full
sequence of keyed writes and the matching return cell. A transfer
must use the single escrow instruction and zero scope.
-/
namespace SoraSwap.CodeEscrowDecode
open CodeEscrowMachine (Cell Event Result Path Leg)
open CodeEscrowSelect (Frame stored select)
open CodeEscrowGuards (account reply)
open CodeEscrowSpec (key spec paths exhaustive)
open CodePolicy (Loaded)
open Escrow (Outcome Row)
open Ledger (Op)

inductive Change where
  | opened | accepted (triggered : Bool) | cancelled | refunded
  deriving Repr, DecidableEq

structure Raw where
  change : Change
  transfer : Option (Cell × Cell × Cell × Cell)
  deriving Repr, DecidableEq

def packets (log : List Event) := log.filterMap fun e => match e with
  | .payment pc op args => some (pc,op,args)
  | _ => none

def writes (log : List Event) := log.filterMap fun e => match e with
  | .write k v => some (k,v)
  | _ => none

def edit : Change → List (Cell × Cell)
  | .opened =>
    [(key 26,.encoded 15 .authority),(key 14,.encoded 15 .taker),
     (key 20,.encoded 21 .asset),(key 16,.encoded 17 .qty),
     (key 12,.encoded 8 .expiry),(key 11,.encoded 8 .code),
     (key 7,.encoded 8 (.lit 9)),(key 19,.encoded 8 (.lit 13)),(key 28,.encoded 8 (.lit 13))]
  | .accepted b =>
    let i : Cell := if b then .eventId else .id
    [(key 7 i,.encoded 8 (.lit 18)),(key 19 i,.encoded 8 .slot)]
  | .cancelled => [(key 7,.encoded 8 (.lit 27)),(key 28,.encoded 8 .slot)]
  | .refunded => [(key 7,.encoded 8 (.lit 37)),(key 28,.encoded 8 .slot)]

def changes : List Change := [.opened,.accepted false,.accepted true,.cancelled,.refunded]

def parse (r : Result) : Option Raw := do
  let .returned vs := r.final | none
  let change ← changes.find? (fun m => writes r.log == edit m)
  guard (vs = if change = .opened then [.raw 0] else [.field 16])
  match packets r.log with
  | [] => return ⟨change,none⟩
  | [(1290,44,[a,b,c,q,.raw 0])] => return ⟨change,some (a,b,c,q)⟩
  | _ => none

def exit (m : Change) (dst : Cell) : Leg → Option Raw
  | .self => none
  | .zero => some ⟨m,none⟩
  | .paid => some ⟨m,some (.field 22,dst,.field 20,.field 16)⟩

def expected : Path → Option Raw
  | .create (.paid _) => some ⟨.opened,some (.authority,.field 22,.asset,.qty)⟩
  | .take b (.transfer _ l) => exit (.accepted b) (.field 14) l
  | .cancel (.transfer l) => exit .cancelled (.field 26) l
  | .refund (.transfer l) => exit .refunded (.field 26) l
  | _ => none

set_option maxRecDepth 16384 in
theorem inspected : paths.all (fun p => parse (spec p) == expected p) = true := by decide +kernel

theorem decoded (p : Path) : parse (spec p) = expected p := by
  exact eq_of_beq (List.all_eq_true.mp inspected p (exhaustive p))

variable {n : Nat}

def asset (f : Frame n) : Cell → Option Ledger.Asset
  | .asset => some f.asset
  | .field 20 => f.row.map (·.terms.asset)
  | _ => none

def quantity (f : Frame n) : Cell → Option Nat
  | .qty => some f.qty
  | .field 16 => f.row.map (·.terms.amount)
  | _ => none

def packet (f : Frame n) : Option (Cell × Cell × Cell × Cell) → Option (Option (Op n))
  | none => some none
  | some (a,b,c,q) => do
    return some ⟨← asset f c,.transfer (← account f a) (← account f b) (← quantity f q)⟩

structure Proposal (n : Nat) where
  op : Option (Op n)
  row : Row n
  result : Option Nat

def closing (f : Frame n) (r : Row n) (m : Outcome) (op : Option (Op n)) : Proposal n :=
  ⟨op,{r with result := some ⟨f.caller,f.slot,m⟩},some r.terms.amount⟩

def resolve (f : Frame n) (raw : Raw) : Option (Proposal n) := do
  let op ← packet f raw.transfer
  match raw.change with
  | .opened => return ⟨op,⟨⟨f.caller,f.asset,f.qty,f.expiry.toNat,
      .escrow f.taker f.code.toNat⟩,f.slot,none⟩,none⟩
  | .accepted b =>
    let r ← f.row
    return closing f r (.accepted (stored r).2 b) op
  | .cancelled => return closing f (← f.row) .cancelled op
  | .refunded => return closing f (← f.row) .refunded op

def inspect (file : CodeImage.File) (f : Frame n) :=
  CodeEscrowMachine.invoke (CodeEscrowBlocks.load file) f.method (reply f)

def preview (file : CodeImage.File) (f : Frame n) :=
  ((inspect file f).bind parse).bind (resolve f)

theorem actual {x : Loaded} (ok : CodeEscrowImage.Checked x) (f : Frame n) :
    preview x.file f = (expected (select f)).bind (resolve f) := by
  rw [preview,inspect,CodeEscrowGuards.actual ok,Option.bind_some,decoded]

end SoraSwap.CodeEscrowDecode
