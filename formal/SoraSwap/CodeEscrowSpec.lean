/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowStep

/-!
Ordered traces, including writes proposed before a self-transfer
abort. Only a returned and admitted call can make a write durable.
-/
namespace SoraSwap.CodeEscrowSpec
open CodeEscrowMachine

def key (k : Nat) (subject : Cell := .id) : Cell := .key k (.encoded 6 subject)

def success (log : List Event) (v : Cell := .raw 0) : Result := ⟨.returned [v],log⟩

def abort (log : List Event) (code : Nat) : Result :=
  ⟨.aborted 10 code,log ++ [.publish (.lit 10)]⟩

def compareAccounts (a b : Cell) : List Event :=
  [.publish a,.publish b,.test 0x5f b a]

def pay (a b coin q : Cell) : List Event :=
  let args := [a,b,coin,q,Cell.raw 0]
  args.map Event.publish ++ [.payment 1290 44 args]

def positive (q : Cell) := Event.test 0x1014e q (.lit 25)

def signedExpiry (timed : Bool) : List Event :=
  [.lookup (key 26),positive .qty,.test 0x1010a .expiry (.lit 13)] ++
    if timed then [.test 0x1010f .expiry .slot] else []

def valid (timed : Bool) := signedExpiry timed ++ [Event.test 0x1010e .code (.lit 13)]

def deposit (timed : Bool) :=
  valid timed ++ [.lookup (.lit 22),positive .qty] ++ compareAccounts .authority (.field 22)

def opened : List Event :=
  [.write (key 26) (.encoded 15 .authority),.write (key 14) (.encoded 15 .taker),
   .write (key 20) (.encoded 21 .asset),.write (key 16) (.encoded 17 .qty),
   .write (key 12) (.encoded 8 .expiry),.write (key 11) (.encoded 8 .code),
   .write (key 7) (.encoded 8 (.lit 9)),.write (key 19) (.encoded 8 (.lit 13)),
   .write (key 28) (.encoded 8 (.lit 13))]

def create : Create → Result
  | .duplicate => abort [.lookup (key 26)] 3
  | .zero => abort [.lookup (key 26),positive .qty] 4
  | .expired => abort (signedExpiry true) 5
  | .invalid t => abort (valid t) 6
  | .self t => abort (deposit t) 15
  | .paid t => success (deposit t ++ pay .authority (.field 22) .asset .qty ++ opened)

def triggerId : List Event := [.publish (.lit 31),.publish .json,.publish (.lit 32),.event 32]
def trigger := triggerId ++ [.publish .json,.publish (.lit 33),.event 33]

def identifier (b : Bool) : Cell := if b then .eventId else .id
def start (b : Bool) := if b then trigger else []
def required := [26,14,20,16,12,11,7]
def check (b : Bool) := required.map fun i => Event.lookup (key i (identifier b))

def missing (e : Exit) (field : Gap) : Result :=
  let b := e == .trigger
  abort (start b ++ (check b).take (required.idxOf field.index + 1))
    (if field = .maker then 1 else 2)

def status (b : Bool) : List Event :=
  [.lookup (key 7 (identifier b)),.test 0x1010a (.field 7) (.lit 9)]

def condition (b : Bool) : List Event :=
  [.lookup (key 11 (identifier b)),.test 0x1010a (.field 11) (if b then .eventCode else .code)]

def expiry (b : Bool) : List Event :=
  [.lookup (key 12 (identifier b)),.test 0x1010e (.field 12) (.lit 13)]

def live (b timed : Bool) :=
  start b ++ check b ++ status b ++ condition b ++ expiry b ++
    if timed then [Event.test 0x1010d .slot (.field 12)] else []

def verified (b timed : Bool) :=
  live b timed ++ [.lookup (key 14 (identifier b))] ++
    if b then [] else compareAccounts (.field 14) .authority

def close (subject : Cell) (value slot : Nat) : List Event :=
  [.write (key 7 subject) (.encoded 8 (.lit value)),.write (key slot subject) (.encoded 8 .slot),
   .lookup (key 20 subject),.lookup (.lit 22),positive (.field 16)]

def finish (front : List Event) (dst : Cell) : Leg → Result
  | .zero => success front (.field 16)
  | .self => abort (front ++ compareAccounts (.field 22) dst) 15
  | .paid => success (front ++ compareAccounts (.field 22) dst ++
      pay (.field 22) dst (.field 20) (.field 16)) (.field 16)

def take (b : Bool) : Take → Result
  | .closed => abort (start b ++ check b ++ status b) 7
  | .mismatch => abort (start b ++ check b ++ status b ++ condition b) 8
  | .expired => abort (live b true) 9
  | .transfer t leg =>
    let subject := identifier b
    finish (verified b t ++ [.lookup (key 16 subject)] ++ close subject 18 19) (.field 14) leg

def maker := check false ++ [.lookup (key 26)] ++ compareAccounts (.field 26) .authority

def cancel : Cancel → Result
  | .wrong => abort maker 11
  | .closed => abort (maker ++ status false) 7
  | .transfer leg => finish (maker ++ status false ++ [.lookup (key 16)] ++ close .id 27 28)
      (.field 26) leg

def deadline := check false ++ status false ++ expiry false
def elapsed := deadline ++ [Event.test 0x1010e .slot (.field 12)]

def refund : Refund → Result
  | .closed => abort (check false ++ status false) 7
  | .noExpiry => abort deadline 12
  | .live => abort elapsed 13
  | .transfer leg => finish (elapsed ++ [.lookup (key 16),.lookup (key 26)] ++ close .id 37 28)
      (.field 26) leg

def view (b : Bool) : Result :=
  let value := fun i => if b then Cell.field i else .lit 13
  let cells := [if b then Cell.lit 9 else .lit 13,if b then .field 16 else .lit 25,
    value 12,value 11,value 7,.calc 0x10105 (value 19) (value 28)]
  ⟨.returned cells,[26,16,12,11,7,19,28].map fun k => .lookup (key k)⟩

def spec : Path → Result
  | .create why => create why
  | .invalid b => abort (if b then trigger else triggerId) 14
  | .gap e field => missing e field
  | .wrong t => abort (verified false t) 10
  | .take b why => take b why
  | .cancel why => cancel why
  | .refund why => refund why
  | .config => success [.lookup (.lit 22)] (.field 22)
  | .main => success [] (.lit 9)
  | .state b => view b

def paths : List Path :=
  [.create .duplicate,.create .zero,.create .expired,
   .create (.invalid false),.create (.self false),.create (.paid false),
   .create (.invalid true),.create (.self true),.create (.paid true),
   .invalid false,.invalid true,.gap .accept .maker,
   .gap .accept .taker,.gap .accept .asset,.gap .accept .amount,
   .gap .accept .expiry,.gap .accept .code,.gap .accept .status,
   .gap .trigger .maker,.gap .trigger .taker,.gap .trigger .asset,
   .gap .trigger .amount,.gap .trigger .expiry,.gap .trigger .code,
   .gap .trigger .status,.gap .cancel .maker,.gap .cancel .taker,
   .gap .cancel .asset,.gap .cancel .amount,.gap .cancel .expiry,
   .gap .cancel .code,.gap .cancel .status,.gap .refund .maker,
   .gap .refund .taker,.gap .refund .asset,.gap .refund .amount,
   .gap .refund .expiry,.gap .refund .code,.gap .refund .status,
   .wrong false,.wrong true,.take false .closed,
   .take false .mismatch,.take false .expired,.take false (.transfer false .zero),
   .take false (.transfer false .self),.take false (.transfer false .paid),.take false (.transfer true .zero),
   .take false (.transfer true .self),.take false (.transfer true .paid),.take true .closed,
   .take true .mismatch,.take true .expired,.take true (.transfer false .zero),
   .take true (.transfer false .self),.take true (.transfer false .paid),.take true (.transfer true .zero),
   .take true (.transfer true .self),.take true (.transfer true .paid),.cancel .wrong,
   .cancel .closed,.cancel (.transfer .zero),.cancel (.transfer .self),
   .cancel (.transfer .paid),.refund .closed,.refund .noExpiry,
   .refund .live,.refund (.transfer .zero),.refund (.transfer .self),
   .refund (.transfer .paid),.main,.config,
   .state false,.state true]

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem exhaustive (p : Path) : p ∈ paths := by
  cases p <;> repeat' first | decide +kernel | (rename_i x; cases x)

end SoraSwap.CodeEscrowSpec
