/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeWire

/-! The ordinary transfer policy uses the exact authorizing subject,
transaction transcript, user source, enforced control and implicit receive.
One atomic group shares its ordered binding across all its effects.
Each independent success gets its own single-leg binding. -/
namespace SoraSwap.PurposeFrames
open StateRoot (Bytes Word utf8 domain)
open NoritoChecksum (little)
open CompactField (pack vector)
open PurposeWire (frame tuple stream bounded sized)

inductive Mode where
  | direct | atomic | independent
  deriving DecidableEq

structure Leg where
  source : Bytes
  destination : Bytes
  amount : Bytes
  deriving DecidableEq

inductive Operation where
  | transfer (mode : Mode) (legs : List Leg)
  | supply (mint : Bool) (wallet amount : Bytes)
  deriving DecidableEq

structure Instruction where
  subject : Bytes
  operation : Operation
  deriving DecidableEq

def tag : Mode → String
  | .direct => "asset transfer"
  | .atomic => "atomic asset transfer batch"
  | .independent => "independent asset transfer batch"

def text (s : String) := pack (utf8 s)
def empty := little 8 0

def supplyFields (subject : Bytes) (mint : Bool) (wallet amount : Bytes) : List Bytes :=
  [text "iroha:fastpq:supply-authorization:v1",[if mint then 1 else 0],
    text (if mint then "ordinary-mint" else "ordinary-burn"),empty,subject,wallet,amount]

def debit (subject : Bytes) : List Bytes := [text "user",[1] ++ pack subject]
def transcript (m : Mode) := [text "transaction",text (tag m),empty]
def policy := [text "User",empty]
def control := [text "Enforce",text "implicit-receive"]
def fields (l : Leg) := [l.source,l.destination,l.amount]
def encode (l : Leg) := tuple (fields l)
def bindings (legs : List Leg) := vector (legs.map encode)

def transfers (subject : Bytes) (mode : Mode) (legs : List Leg) :=
  [frame .debit (tuple (debit subject)),frame .tx (tuple (transcript mode)),
    frame .source (tuple policy),frame .control (tuple control),frame .account subject,
    frame .legs (bindings legs)]

def transferDomain := domain "iroha:fastpq:quantity-authorization:v1"

def original (x : Instruction) :=
  match x.operation with
  | .supply mint wallet amount => frame .supply (tuple (supplyFields x.subject mint wallet amount))
  | .transfer m legs => transferDomain ++ stream (transfers x.subject m legs)

def purpose (x : Instruction) : Word := StateRoot.hash (original x)

def authorization (x : Instruction) : QuantityAuthority.Authorization :=
  ⟨x.subject,purpose x⟩

def shape (m : Mode) (legs : List Leg) :=
  match m with
  | .direct | .independent => decide (legs.length = 1)
  | .atomic => !legs.isEmpty

def transferOk (subject : Bytes) (m : Mode) (legs : List Leg) :=
  shape m legs && decide (subject.length < 16384) && bounded (debit subject) &&
  bounded (transcript m) && bounded policy && bounded control &&
  legs.all (fun l => bounded (fields l)) && bounded (legs.map encode) &&
  decide (legs.length < 256^8) && sized (transfers subject m legs)

def valid (x : Instruction) :=
  match x.operation with
  | .transfer m legs => transferOk x.subject m legs
  | .supply mint wallet amount =>
    let parts := supplyFields x.subject mint wallet amount
    bounded parts && decide ((tuple parts).length < 256^8)

variable {m : Mode} {legs : List Leg} {subject : Bytes}

theorem nonempty (ok : transferOk subject m legs = true) :
    legs ≠ [] ∧ (m ≠ .atomic → legs.length = 1) := by
  have yes : shape m legs = true := by
    simp only [transferOk,Bool.and_eq_true] at ok
    exact ok.1.1.1.1.1.1.1.1.1
  cases m <;> simp [shape] at yes ⊢
  all_goals simp_all
  all_goals intro eq; simp [eq] at yes

theorem sizes (ok : transferOk subject m legs = true) :
    (∀ l ∈ legs, bounded (fields l) = true) ∧ CompactField.Fits (legs.map encode) ∧
    sized (transfers subject m legs) = true := by
  simp only [transferOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨_,each⟩,compact⟩,count⟩,rest⟩ := ok
  exact ⟨each,⟨by simpa,by simpa only [bounded,List.all_eq_true,decide_eq_true_eq] using compact⟩,rest⟩

end SoraSwap.PurposeFrames
