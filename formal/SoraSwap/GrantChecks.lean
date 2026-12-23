/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.GrantWallet
import SoraSwap.GrantBook
import SoraSwap.GrantVectors
import SoraSwap.PurposeTickets

/-! Synthetic account, scope and frame substitutions. No real ledger,
permissions or user credentials are used. -/
namespace SoraSwap.GrantChecks
open GrantBook (Claim Column Table)
open QuantityVectors (keys)
open GrantWallet (read)
open GrantVectors (data account)
open PurposeVectors (leg)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def key : SigningBoundary.Seed := ⟨0x58 :: List.replicate 31 0x66,by simp⟩

def definition := keys.definition 0
def wallet := keys.wallet 0 0

theorem holder :
    AccountHeader.identifier key.val = data "deployer" ∧
    GrantWallet.global (AccountHeader.identifier key.val) definition = wallet ∧
    GrantAccount.encode (AccountHeader.identifier key.val) ≠ account := by decide +kernel

theorem source :
    read definition wallet = some (data "deployer") ∧
    read definition (leg "direct.0").source = some (data "deployer") ∧
    read definition (leg "atomic.0").source = none ∧
    read definition (wallet ++ [0]) = none ∧
    read (definition.reverse) wallet = none ∧
    read definition (GrantWallet.global (data "identifier") definition) =
      some (data "identifier") := by decide +kernel

def row : Claim :=
  ⟨⟨CodeC10Catalog.book.head (by decide +kernel),"batch_amm.epoch_auction","settle",2,1⟩,
    ⟨3,some ⟨3,7⟩,some 9⟩,account⟩
def table : Table := [[some row],[some row]]

theorem actor :
    GrantBook.lookup table 3 = some account ∧ GrantBook.lookup table 9 = none ∧
    GrantBook.lookup [] 3 = none ∧
    GrantBook.lookup [[none],[some row]] 3 = some account := by decide +kernel

theorem stamps :
    table ≠ [[some row]] ∧ table ≠ [[some row,some row]] ∧
    row ≠ {row with origin := {row.origin with grant := none}} ∧
    row ≠ {row with origin := {row.origin with active := some ⟨3,8⟩}} ∧
    row ≠ {row with account := GrantAccount.encode (data "deployer")} ∧
    row ≠ {row with place := {row.place with address := 3}} := by decide +kernel

theorem self :
    GrantWallet.touched QuantityVectors.selfPay = [1,1] ∧
    GrantWallet.charged QuantityVectors.selfPay = some 1 ∧
    GrantWallet.charged QuantityVectors.burn = some 0 ∧
    GrantWallet.charged QuantityVectors.mint = none ∧
    GrantWallet.touched (n := 2) ⟨0,.registerOnce⟩ = [] := by decide +kernel

end SoraSwap.GrantChecks
