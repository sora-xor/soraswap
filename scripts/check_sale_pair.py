# SPDX-License-Identifier: Apache-2.0
"""Bind the fixed launchpad executor pair, cache and pre-seed contribution path.

The factory's immutable address must resolve to this initialized executor.
Assume faithful typed view results, empty initial maps, atomic rollback and
the caller, ledger, clock and quantity assumptions of the custody projection.
Seeding, activation and external calls that change custody are out of scope.
"""
from __future__ import annotations

import re

import check_sale_issuance as issuance
import check_sale_lifecycle as lifecycle
from contract_projection import reviewed_tokens
from verify_contract_proofs import permission_tokens as tokens

CONTRACT = issuance.CONTRACT
EXECUTOR = issuance.EXECUTOR
MODEL = issuance.MODEL.with_name("SalePair.lean")


def require_once(words, fragment):
    pattern = tokens(fragment)
    if sum(words[i:i+len(pattern)] == pattern for i, w in enumerate(words) if w == pattern[0]) != 1:
        raise ValueError(f"review sale pair binding near {' '.join(pattern[:4])}")


def project(source, executor):
    # Includes the factory constructor, both cache writes, the full pair
    # assertion, sale owner lookup, contribution call and executor_config.
    lifecycle.check(source, lifecycle.MODEL.read_text())
    if executor != EXECUTOR.read_text():
        issuance.check(source, issuance.MODEL.read_text(), executor)
    factory = reviewed_tokens(source)
    require_once(factory, "state bytes SeedExecutorContract;")
    for field in ("ExecutorBaseAsset", "ExecutorQuoteAsset"):
        require_once(factory, f"state StateMap<bytes, AssetDefinitionId> {field};")
    for field in ("SaleAsset", "PaymentAsset"):
        require_once(factory, f"state StateMap<Name, AssetDefinitionId> {field};")
    # No extra cache writes, new address sources or additional pair readers.
    for name, count in (("SeedExecutorContract", 11), ("ExecutorBaseAsset", 4),
                        ("ExecutorQuoteAsset", 3), ("assert_seed_pair", 4)):
        if factory.count(name) != count:
            raise ValueError(f"unreviewed use of {name}")
    require_once(factory, """kotoage fn configure_seed_liquidity(
        Name sale, quantity payment_amount, quantity sale_amount,) authorize(Entry) {
        assert_sale_owner(sale: sale);
        require(Seeded.get(sale).unwrap_or(0) == 0, SaleFactoryError::SaleSeeded);
        assert_seed_pair(sale: sale);
        require(payment_amount > zero_quantity() && sale_amount > zero_quantity(),
            SaleFactoryError::InvalidAmount,);
        SeedPaymentAmount[sale] = payment_amount;
        SeedSaleAmount[sale] = sale_amount;
    }""")

    ex = tokens(executor)
    require_once(ex, """fn zero_quantity() -> quantity {
        let quantity zero = 0; return zero;
    }""")
    require_once(ex, """hajimari(bytes pool_contract, AssetDefinitionId base_asset,
        AssetDefinitionId quote_asset, AccountId sale_factory_account, AccountId guardian,) {
        require(base_asset != quote_asset, LaunchpadLiquidityExecutorError::IdenticalAssets);
        let executor_account = context::seiyaku_subject();
        require(executor_account != context::authority()
            && sale_factory_account != context::authority()
            && sale_factory_account != executor_account
            && guardian != context::authority()
            && guardian != executor_account
            && guardian != sale_factory_account,
            LaunchpadLiquidityExecutorError::InvalidAuthoritySeparation,);
        ExecutorInitialized = 1; ExecutorOwner = context::authority(); ExecutorGuardian = guardian;
        ExecutorPaused = 1; PoolContract = pool_contract; BaseAsset = base_asset; QuoteAsset = quote_asset;
        ExecutorContractAccount = executor_account; SaleFactoryContractAccount = sale_factory_account;
        SeedCount = 0; TotalBaseAmount = zero_quantity(); TotalQuoteAmount = zero_quantity();
        TotalShares = zero_quantity(); LastSeedSlot = 0;
    }""")
    # Each asset occurs only in its declaration, initialization, the view
    # reviewed above and one read for the later seed transfer.
    for field, amount in (("BaseAsset", "amount_in"), ("QuoteAsset", "min_out")):
        require_once(ex, f"state AssetDefinitionId {field};")
        require_once(ex, f"asset: {field}, amount: {amount},")
        if ex.count(field) != 4:
            raise ValueError(f"unreviewed use of {field}")
    return PROJECTION


def check(source, model, executor=None):
    expected = project(source, EXECUTOR.read_text() if executor is None else executor)
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + expected + "\n" not in code):
        raise ValueError("review the fixed executor and pair cache against SalePair.Projection")


PROJECTION = """namespace Projection

structure Pair where
  base : Ledger.Asset
  quote : Ledger.Asset
  deriving DecidableEq

structure Executor (n : Nat) where
  pair : Pair
  account : Fin n
  owner : Fin n
  factory : Fin n
  guardian : Fin n

def setup (e : Executor n) : Option Pair :=
  if e.pair.base ≠ e.pair.quote ∧ e.account ≠ e.owner ∧ e.factory ≠ e.owner ∧
     e.factory ≠ e.account ∧ e.guardian ≠ e.owner ∧ e.guardian ≠ e.account ∧
     e.guardian ≠ e.factory then some e.pair else none

def checkPair (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n) :=
  let p := cache.getD e.pair
  if c.payment = p.base ∧ c.token = p.quote then some p else none

def configure (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n)
    (s : Launchpad.Sale) (caller : Fin n) (payment tokens : Nat) : Option Pair := do
  if caller ≠ c.owner ∨ s.phase = .seeded then none else
  let p ← checkPair e cache c
  if 0 < payment ∧ 0 < tokens then some p else none

def purchase (e : Executor n) (cache : Option Pair) (c : SaleIssuance.Terms n)
    (auth : Ledger.Admit n) (s : SaleIssuance.State n) (buyer : Fin n)
    (active fresh : Bool) (height paid : Nat) : Option (SaleIssuance.State n × Pair) := do
  let p ← checkPair e cache c
  let out ← SaleIssuance.Projection.contribute c auth s buyer active fresh true height paid
  return (out, p)

inductive History (e : Executor n) (f : Factory n) (origin : Ledger.State n) :
    Ledger.State n → List Nat → Book → Option Pair → Prop
  | init : setup e = some e.pair → History e f origin origin [] empty none
  | create {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat} {cache : Option Pair}
      {s : SaleIssuance.State n} {a : SaleIssuance.Status n} {auth : Ledger.Admit n} :
      History e f origin l names b cache → (f.terms id).factory = f.account →
      SaleIssuance.Projection.create (f.terms id) (status a names b id) auth l = some s →
      History e f origin s.ledger (id :: names) (addSale b id s.sale) cache
  | configure {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {cache : Option Pair} {p : Pair} {caller : Fin n} {payment tokens : Nat} :
      History e f origin l names b cache → id ∈ names →
      Projection.configure e cache (f.terms id) (b.sale id) caller payment tokens = some p →
      History e f origin l names b (some p)
  | pay {l : Ledger.State n} {names : List Nat} {b : Book} {id : Nat}
      {cache : Option Pair} {p : Pair} {s : SaleIssuance.State n} {auth : Ledger.Admit n}
      {buyer : Fin n} {active fresh : Bool} {height paid : Nat} :
      History e f origin l names b cache → id ∈ names →
      purchase e cache (f.terms id) auth (row f l b id) buyer active fresh height paid = some (s, p) →
      History e f origin s.ledger names (record b id s.sale) (some p)
  | close {l : Ledger.State n} {names : List Nat} {b t : Book} {cache : Option Pair}
      {id now caller : Nat} {byOwner : Bool} :
      History e f origin l names b cache →
      request (config f) now caller id byOwner b = some t → History e f origin l names t cache
  | tick {l : Ledger.State n} {names : List Nat} {b : Book} {cache : Option Pair} {now limit : Nat} :
      History e f origin l names b cache →
      History e f origin l names (SaleLifecycle.Projection.tick (config f) now limit b).1 cache

end Projection"""


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Launchpad executor pair, cache and accepted payments match SalePair.Projection")
