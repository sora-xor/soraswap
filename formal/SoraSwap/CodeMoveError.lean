/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveBlocks
import SoraSwap.CodePoolABI

/-!
Read the actual enum selected by the jump to the abort service. Bind
the table to the CNTR declaration, check the entire framed literal and
require exactly one variant with the selected code and name.
-/
namespace SoraSwap.CodeMoveError
open CodeImage (File)
open CodeMoveBlocks (site)
open CodeMoveSpec (Kind)
open CodeHeader (Header part next)
open CodeRouteRecord (identifier sameBytes metadata)
open CodeBinding (Within kind start data body size payload contents)
open NoritoChecksum (crc read)

def identity : Kind → String
  | .auction => "EpochAuction::EpochAuctionError"
  | .bridge => "SccpBridge::SccpBridgeError"
  | .cover => "PolicyManager::PolicyManagerError"
  | .pool => "DlmmPool::DlmmPoolError"
  | .hooks => "DlmmHookManager::DlmmHookManagerError"
  | .escrow => "ConditionalEscrow::EscrowError"
  | .farm => "Farm::FarmError"
  | .intents => "IntentSettlementRouter::IntentError"
  | .seed => ""
  | .sale => "SaleFactory::SaleFactoryError"
  | .margin => "PortfolioMargin::MarginError"
  | .operators => "OperatorRegistry::OperatorError"
  | .options => "OptionsFactory::OptionsFactoryError"
  | .perps => "PerpsEngine::PerpsEngineError"
  | .referral => "ReferralRegistry::ReferralError"

def label : Kind → String
  | .options => "InvalidAuthoritySeparation"
  | .pool | .hooks => "CustodySelfTransfer"
  | .margin => "IncompleteMarketConfiguration"
  | .perps => "InvalidAmount"
  | .seed => ""
  | _ => "SelfTransfer"

def vector (h : Header) : Option (Nat × Header) := do
  let count := part h.raw 0 8
  guard (8 ≤ h.size ∧ count ≤ h.size - 8)
  return (count,⟨h.size-8,h.raw >>> 64⟩)

def variants (k : Kind) : Nat → Header → Bool → Bool
  | 0,h,found => h.size == 0 && found
  | n+1,h,found => Id.run do
    let some (row,rest) := next h | return false
    let some (name,more) := next row | return false
    let some (code,last) := next more | return false
    if last.size != 0 || code.size != 4 then return false
    let matchName := sameBytes name (identifier (label k))
    if code.raw == k.error then
      return !found && matchName && variants k n rest true
    return !matchName && variants k n rest found

def inspect (k : Kind) (row : Header) : Bool := Id.run do
  let some (name,more) := next row | return false
  let some (table,last) := next more | return false
  let some (n,h) := vector table | return false
  return last.size == 0 && sameBytes name (identifier (identity k)) && variants k n h false

def findRow (k : Kind) (value : Header) : Nat → Header → Bool → Bool
  | 0,h,found => h.size == 0 && found
  | n+1,h,found => Id.run do
    let some (row,rest) := next h | return false
    let some (name,_) := next row | return false
    if sameBytes name (identifier (identity k)) then
      return !found && row.raw == value.raw && row.size == value.size && findRow k value n rest true
    return findRow k value n rest found

def declared (f : File) (k : Kind) (value : Header) := Id.run do
  let some h := metadata f 11 | return false
  let some (n,rows) := vector h | return false
  return findRow k value n rows false && inspect k value

def bound (f : File) (k : Kind) :=
  let i := (site k).table
  let n := size f i
  Within f i ∧ kind f i = 0 ∧ 40 ≤ n ∧ n < 65536 ∧
    part f.raw (start f i) 5 = 0x010900 ∧
    part f.raw (start f i + 5) 1 = n / 256 ∧
    part f.raw (start f i + 6) 1 = n % 256 ∧
    part f.raw (data f i) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f i + 23) 8 = n - 40 ∧ part f.raw (data f i + 39) 1 = 2 ∧
    declared f k ⟨n-40,part f.raw (body f i) (n-40)⟩ = true ∧
    part f.raw (data f i + 31) 8 = (crc (contents f i)).toNat ∧
    part f.raw (data f i + n) 32 = read (PayloadHash.signing (payload f i))

instance (f : File) (k : Kind) : Decidable (bound f k) := by
  unfold bound
  dsimp only
  infer_instance

def check (f : File) (k : Kind) := k == .seed || decide (bound f k)

theorem named {f : File} {k : Kind} (ok : check f k = true) (rejects : k ≠ .seed) :
    bound f k := by
  simpa [check,rejects] using ok

end SoraSwap.CodeMoveError
