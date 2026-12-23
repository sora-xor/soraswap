# SPDX-License-Identifier: Apache-2.0
"""Bind the seed plan, nested executor calls and DLMM legs to SaleActivation.

The selected executor, the pool, and their configuration are authenticated
inputs. The factory and pool vault use separate accounts. The projection
includes the private activate_seed call after any close or extra deposit.
"""
import re

import check_liquidity as liquidity
import check_sale_payout as payout
import check_sale_pair as pair
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import permission_tokens as tokens

MODEL = payout.MODEL.with_name("SaleActivation.lean")
FACTORY = payout.CONTRACT
EXECUTOR = payout.lifecycle.issuance.EXECUTOR


def require_functions(source, patterns):
    words = reviewed_tokens(source) if patterns is FACTORY_CALLS else tokens(source)
    table = declarations(words)
    for fragment in patterns:
        shape = tokens(fragment.replace("E::", "LaunchpadLiquidityExecutorError::"))
        name = shape[shape.index("fn")+1]
        expected = ("kotoage", "assetOps") if shape[0] == "kotoage" else ("private", "initializer")
        starts = [i for i, word in enumerate(words) if word == shape[0]
                  and words[i:i+len(shape)] == shape]
        if table.get(name, ())[:2] != expected or len(starts) != 1:
            raise ValueError(f"review the {name} activation path")


def check(factory, executor, model, pool=None, inventory=None):
    payout.check(factory, payout.MODEL.read_text())
    pair.check(factory, pair.MODEL.read_text(), executor)
    liquidity.check(liquidity.POOL.read_text() if pool is None else pool, liquidity.MODEL.read_text())
    require_functions(factory, FACTORY_CALLS)
    require_functions(executor, EXECUTOR_CALLS)
    if inventory is None:
        inventory = MODEL.with_name("SaleInventory.lean").read_text()
    check_model(model, PROJECTION)
    check_model(inventory, INVENTORY)
    leg = """def leg {n : Nat} (vault owner : Fin n) (asset : Asset) (amount : Nat) : List (Op n) :=
  if amount > 0 then [⟨asset, .transfer vault owner amount⟩] else []"""
    if leg not in MODEL.with_name("AuctionSettlement.lean").read_text():
        raise ValueError("review conditional transfer helper")


def check_model(model, expected):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + expected + "\n" not in code):
        raise ValueError("review activation projection")


FACTORY_CALLS = (
    """kotoage fn deposit_seed_inventory(Name sale, quantity amount) authorize(AssetOps) -> quantity {
        require(FactoryWithdrawalOnly == 0, SaleFactoryError::WithdrawalOnly);
        assert_sale_owner(sale: sale);
        require(Seeded.get(sale).unwrap_or(0) == 0, SaleFactoryError::SaleSeeded);
        require(amount > zero_quantity(), SaleFactoryError::InvalidAmount);
        move_asset_if_needed(
            source: context::authority(),
            destination: FactoryAccount,
            asset: SaleAsset
                .get(sale)
                .unwrap_or(PaymentAsset.get(sale).unwrap_or(fallback_asset())),
            amount: amount,
        );
        SeedInventory[sale] = SeedInventory.get(sale).unwrap_or(zero_quantity()) + amount;
        return amount;
    }""",
    """kotoage fn deposit_claim_inventory(Name sale, quantity amount) authorize(AssetOps) -> quantity {
        require(FactoryWithdrawalOnly == 0, SaleFactoryError::WithdrawalOnly);
        assert_sale_owner(sale: sale);
        require(amount > zero_quantity(), SaleFactoryError::InvalidAmount);
        move_asset_if_needed(
            source: context::authority(),
            destination: FactoryAccount,
            asset: SaleAsset
                .get(sale)
                .unwrap_or(PaymentAsset.get(sale).unwrap_or(fallback_asset())),
            amount: amount,
        );
        ClaimInventory[sale] = ClaimInventory.get(sale).unwrap_or(zero_quantity()) + amount;
        return amount;
    }""",
    """kotoage fn seed_liquidity(Name sale) authorize(AssetOps) -> quantity {
        return activate_seed(sale: sale);
    }""",
    """kotoage fn finalize_sale_activation(
        Name sale,
        quantity claim_inventory_amount,
    ) authorize(AssetOps) -> quantity {
        assert_sale_owner(sale: sale);
        if Closed.get(sale).unwrap_or(0) == 0 {
            close_sale_impl(sale: sale);
        }
        if claim_inventory_amount > zero_quantity() {
            move_asset_if_needed(
                source: context::authority(),
                destination: FactoryAccount,
                asset: SaleAsset
                    .get(sale)
                    .unwrap_or(PaymentAsset.get(sale).unwrap_or(fallback_asset())),
                amount: claim_inventory_amount,
            );
            ClaimInventory[sale] = ClaimInventory.get(sale).unwrap_or(zero_quantity())
                + claim_inventory_amount;
        }
        return activate_seed(sale: sale);
    }""",
)

EXECUTOR_CALLS = (
    """fn assert_not_paused() {
        require(ExecutorPaused == 0, E::ExecutorPaused);
    }""",
    """fn assert_sale_factory() {
        require(
            SaleFactoryContractAccount == context::authority(),
            E::SaleFactoryMismatch,
        );
    }""",
    """fn move_seed(
        AccountId source,
        AccountId destination,
        AssetDefinitionId asset,
        quantity amount,
    )
        ensures(
            ledger::asset::balance(account: source, asset_definition: asset) ==
                old(ledger::asset::balance(account: source, asset_definition: asset)) - (source != destination
                ? amount : 0)
        )
        ensures(
            ledger::asset::balance(account: destination, asset_definition: asset) ==
                old(ledger::asset::balance(account: destination, asset_definition: asset)) + (source !=
                destination ? amount : 0)
        )
        ensures(
            forall(AssetDefinitionId coin: ledger::asset::total_supply(asset_definition: coin) ==
                old(ledger::asset::total_supply(asset_definition: coin)))
        )
    {
        if amount > zero_quantity() && source != destination {
            ledger::asset::transfer(
                source: source,
                destination: destination,
                asset_definition: asset,
                amount: amount,
            );
        }
    }""",
    """kotoage fn seed_liquidity(
        quantity amount_in,
        quantity min_out,
    ) authorize(AssetOps) -> quantity
        ensures(result > 0)
        ensures(context::authority() == old(SaleFactoryContractAccount))
    {
        assert_not_paused();
        assert_sale_factory();
        require(
            amount_in > zero_quantity() && min_out > zero_quantity(),
            E::ZeroLiquidity,
        );

        move_seed(
            source: SaleFactoryContractAccount,
            destination: ExecutorContractAccount,
            asset: BaseAsset,
            amount: amount_in,
        );
        move_seed(
            source: SaleFactoryContractAccount,
            destination: ExecutorContractAccount,
            asset: QuoteAsset,
            amount: min_out,
        );
        let minted_shares = DlmmPool::at(address: PoolContract).seed_launchpad_liquidity(
            amount_in: amount_in,
            min_out: min_out,
        );
        require(minted_shares > zero_quantity(), E::PoolSeedFailed);

        SeedCount = SeedCount + 1;
        TotalBaseAmount = TotalBaseAmount + amount_in;
        TotalQuoteAmount = TotalQuoteAmount + min_out;
        TotalShares = TotalShares + minted_shares;
        LastSeedSlot = context::block_height();
        return minted_shares;
    }""",
)

PROJECTION = """namespace Projection

structure Route (n : Nat) where
  caller : Fin n
  executor : Fin n
  allowedFactory : Fin n
  allowedExecutor : Fin n
  vault : Fin n
  base : Ledger.Asset
  quote : Ledger.Asset
  initial : Int
  now : Nat
  plan : Bool
  paused : Bool

def permit (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) : Bool :=
  match s.phase with
  | .ready deadline => decide (e.caller = c.owner ∧ e.now ≤ deadline ∧ e.plan ∧
      c.payment = e.base ∧ c.token = e.quote ∧ r.base > 0 ∧ r.quote > 0 ∧
      s.raised ≥ r.base ∧ s.seed ≥ r.quote ∧ s.inventory ≥ s.sold ∧
      !e.paused ∧ c.factory = e.allowedFactory ∧
      route true true e.executor e.allowedExecutor e.initial r)
  | _ => false

def seeded (s : Launchpad.Sale) (r : Liquidity.Request) :=
  { s with phase := .seeded, seed := s.seed - r.quote }

def proceeds (s : Launchpad.Sale) (r : Liquidity.Request) := s.raised - r.base

structure Result (n : Nat) where
  funded : Ledger.State n
  deposited : Ledger.State n
  ledger : Ledger.State n
  terms : Liquidity.Terms

def activate (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (e : Route n)
    (r : Liquidity.Request) (b q : Liquidity.Side) (l : Ledger.State n)
    (execAuth poolAuth saleAuth : Ledger.Admit n) : Option (Result n) :=
  if permit c s e r then do
    let funded ← Ledger.run execAuth l (pair c.factory e.executor e.base e.quote r.base r.quote)
    let terms ← accept r b.reserve q.reserve b.total
    let added ← Ledger.run poolAuth funded (pair e.executor e.vault e.base e.quote r.base r.quote)
    if terms.minted > 0 then do
      let paid ← Ledger.run saleAuth added
        (AuctionSettlement.Projection.leg c.factory c.treasury c.payment (proceeds s r))
      some ⟨funded, added, paid, terms⟩
    else none
  else none

def commit (s : Launchpad.Sale) (l : Ledger.State n) (r : Liquidity.Request) :
    Option (Result n) → Launchpad.Sale × Ledger.State n × Nat
  | none => (s,l,0)
  | some z => (seeded s r, z.ledger, z.terms.minted)

end Projection"""


INVENTORY = """namespace Projection

def deposit (c : SaleIssuance.Terms n) (s : Launchpad.Sale) (l : Ledger.State n)
    (auth : Ledger.Admit n) (caller : Fin n) (seed : Bool) (amount : Nat) :=
  if caller = c.owner ∧ (seed = false ∨ s.phase ≠ .seeded) ∧
      amount > 0 ∧ caller ≠ c.factory then
    (Ledger.step auth l ⟨c.token, .transfer caller c.factory amount⟩).map fun out =>
      (out, { s with
        inventory := s.inventory + (if seed then 0 else amount)
        seed := s.seed + (if seed then amount else 0) })
  else none

def prepare (f : Factory n) (b : Book) (id : Nat)
    (caller : Fin n) (now : Nat) :=
  if caller = (f.terms id).owner then
    if (b.sale id).phase = .collecting then request (config f) now caller.val id true b
    else some b
  else none

def addClaims (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat)
    (auth : Ledger.Admit n) (caller : Fin n) (amount : Nat) :=
  if amount > 0 then
    (deposit (f.terms id) (b.sale id) l auth caller false amount).map fun (out,sale) =>
      (out, record b id sale)
  else some (l,b)

def finalize (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat)
    (e : Route n) (r : Liquidity.Request) (base quote : Liquidity.Side) (amount : Nat)
    (execAuth poolAuth saleAuth : Ledger.Admit n) := do
  let closed ← prepare f b id e.caller e.now
  let (posted, sales) ← addClaims f l closed id saleAuth e.caller amount
  let z ← activate (f.terms id) (sales.sale id) e r base quote posted execAuth poolAuth saleAuth
  some (z.ledger, record sales id (seeded (sales.sale id) r), z.terms.minted)

def commit (l : Ledger.State n) (b : Book) (result : Option (Ledger.State n × Book × Nat)) :=
  result.getD (l,b,0)

end Projection"""


if __name__ == "__main__":
    check(FACTORY.read_text(), EXECUTOR.read_text(), MODEL.read_text())
    print("Launchpad factory, executor and DLMM activation paths match Lean")
