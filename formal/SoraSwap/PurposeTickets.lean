/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeReader
import SoraSwap.PurposeVectors

/-! Synthetic statement for the native vector's dataspace 4 wallet.
The independently encoded challenge was signed by Node using a fresh
ephemeral Ed25519 key. Only public bytes are retained. The enrollment,
server context and execution roots are fixtures. -/
namespace SoraSwap.PurposeTickets
open PurposeReader (Ticket Directory claim current)
open StatementAuthority (Attempt accepts)
open StatementPermit (authorize advance run)
open StateRoot (Bytes Word)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def word (b : UInt8) : Word := ⟨List.replicate 32 b,by simp⟩
def publicKey : SigningBoundary.Seed :=
  ⟨EventVectors.raw "6bbae43e5a22cf6bc76a57260499788081069f5c8682798dd6f11f1051d68b0a",by decide +kernel⟩
def signature := "7nTON/AbFH3512L5z5EYCKmHimWXwml5/oI2N4386Tkb2pjk0LN/NSY8J9ppGurLq7lH787EqfjJY8+asYXHAg=="

def cut : KeyedReceipt.Cut := ⟨⟨(word 51).val,258,word 5,word 7⟩,true,word 1,word 9⟩
def other := {cut with result := word 11}
def wallet := PurposeVectors.data "atomic.0.source"

def keys : KeyedAssets.Registry 2 where
  wallet := fun _ i => if i.val = 1 then wallet else PurposeVectors.data "atomic.0.destination"
  definition := fun _ => EventVectors.assetId

def index : EventIdentity.Index 2 where
  definition := fun id => if id = EventVectors.assetId then some 7 else none
  wallet := fun id => if id = wallet then some (7,1) else none

def directory : Directory where
  owner := fun id => if id = wallet then some (513,some 4) else none
  enrolled := fun account => if account = 513 then some publicKey else none

def ticket : Ticket 2 := ⟨7,1,⟨513,some 4,publicKey⟩,word 2,word 3,word 4,100,200⟩
def describe := claim 369 cut keys
def attempt : Attempt := ⟨⟨word 2,word 3,100⟩,⟨word 4,signature⟩⟩
def early := {attempt with context := {attempt.context with now := 99}}
def late := {attempt with context := {attempt.context with now := 200}}
def failed := {attempt with request := {attempt.request with signature := ""}}

def signedBytes : Bytes := EventVectors.raw
  ("736f7261737761703a77616c6c65742d73746174656d656e743a7265616465723a76310020333333" ++
    "3333333333333333333333333333333333333333333333333333333333f102010101010101010101" ++
    "01010101010101010101010101010101010101010101010202020202020202020202020202020202" ++
    "02020202020202020202020202020203030303030303030303030303030303030303030303030303" ++
    "03030303030303040404040404040404040404040404040404040404040404040404040404040464" ++
    "c801810407056bbae43e5a22cf6bc76a57260499788081069f5c8682798dd6f11f1051d68b0aeb30" ++
    "77aae1f907ce63b9e1c5716c559143a7fbffac357c1803260a0005545193")

theorem encoding : StatementMessage.encode (describe ticket) = signedBytes := by
  decide +kernel

theorem ownership :
    current directory keys index ticket = true ∧
    current {directory with owner := fun _ => some (514,some 4)} keys index ticket = false ∧
    current {directory with owner := fun _ => some (513,none)} keys index ticket = false ∧
    current {directory with owner := fun _ => some (513,some 5)} keys index ticket = false ∧
    current {directory with owner := fun _ => none} keys index ticket = false ∧
    current {directory with enrolled := fun _ => none} keys index ticket = false ∧
    current directory keys {index with definition := fun _ => some 8} ticket = false ∧
    current directory keys {index with wallet := fun _ => some (7,0)} ticket = false := by
  decide +kernel

theorem accepted : accepts (describe ticket) attempt = true := by
  decide +kernel

theorem issued : authorize describe [ticket] [] attempt = some ticket :=
  StatementPermit.authorize_iff.mpr ⟨by simp,rfl,StatementAuthority.accepts_iff.mp accepted⟩

theorem denied {f : Ticket 2 → StatementMessage.Claim} {r : Attempt}
    (bad : accepts (f ticket) r = false) : authorize f [ticket] [] r = none := by
  cases result : authorize f [ticket] [] r with
  | none => rfl
  | some x =>
    have grant := StatementPermit.authorize_iff.mp result
    obtain rfl := List.mem_singleton.mp grant.member
    exact (Bool.false_ne_true (bad.symm.trans (StatementAuthority.accepts_iff.mpr
      grant.authorized))).elim

/-- The same signature fails when only the closing state changes. -/
theorem wrongSnapshot : authorize (claim 369 other keys) [ticket] [] attempt = none := by
  apply denied
  decide +kernel

theorem invalid :
    authorize describe [ticket] [] early = none ∧
    authorize describe [ticket] [] late = none ∧
    authorize describe [ticket] [] failed = none ∧
    authorize describe [ticket,ticket] [] attempt = none :=
  ⟨denied (by decide +kernel),denied (by decide +kernel),denied (by decide +kernel),rfl⟩

/-- A refused request leaves the nonce fresh. The first valid grant
consumes it, independently of later checks on the wallet or evidence. -/
theorem replay :
    run describe [ticket] [] [failed,attempt,attempt] =
      ⟨[word 4],[none,some ticket,none]⟩ := by
  have spent : authorize describe [ticket] [attempt.request.nonce] attempt = none :=
    StatementPermit.blocked List.mem_cons_self
  simp only [run,invalid.2.2.1,issued,spent,advance,Option.isSome_none,Option.isSome_some,
    Bool.false_eq_true,ite_false,ite_true]
  rfl

end SoraSwap.PurposeTickets
