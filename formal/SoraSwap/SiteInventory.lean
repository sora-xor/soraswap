/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAccess

/-!
Every ambiguous pair of public method and operation kinds, excluding
the TWAMM tick. The count is the number of distinct ordered site words.
Review changes against python3 scripts/check_path_sites.py.
-/
namespace SoraSwap.SiteInventory

def ambiguous : List (String × List AssetAccess.Op × Nat) := [
  ("batch_amm.epoch_auction.cancel_order",[.transfer],2),
  ("batch_amm.epoch_auction.settle_order",[.transfer],4),
  ("batch_amm.epoch_auction.settle_order",[.transfer,.transfer],2),
  ("dlmm.dlmm_pool.add_position_liquidity",[.transfer],2),
  ("dlmm.dlmm_pool.collect_position_fees",[.transfer],2),
  ("dlmm.dlmm_pool.remove_position_liquidity",[.transfer],2),
  ("dlmm.dlmm_pool.seed_bin",[.transfer],2),
  ("dlmm.dlmm_pool.seed_launchpad_liquidity",[.transfer],2),
  ("dlmm.dlmm_pool.swap_exact_in",[.transfer],2),
  ("dlmm.dlmm_pool.swap_exact_in_base",[.transfer],2),
  ("dlmm.dlmm_pool.swap_exact_in_quote",[.transfer],2),
  ("dlmm.dlmm_router.route_exact_in_base",[.transfer,.transfer],2),
  ("dlmm.dlmm_router.route_exact_in_base",[.transfer,.transfer,.transfer],4),
  ("dlmm.dlmm_router.route_exact_in_base",[.transfer,.transfer,.transfer,.transfer],2),
  ("dlmm.dlmm_router.route_exact_in_quote",[.transfer,.transfer],2),
  ("dlmm.dlmm_router.route_exact_in_quote",[.transfer,.transfer,.transfer],4),
  ("dlmm.dlmm_router.route_exact_in_quote",[.transfer,.transfer,.transfer,.transfer],2),
  ("dlmm.dlmm_router.route_swap",[.transfer,.transfer],2),
  ("dlmm.dlmm_router.route_swap",[.transfer,.transfer,.transfer],4),
  ("dlmm.dlmm_router.route_swap",[.transfer,.transfer,.transfer,.transfer],2),
  ("intents.settlement_router.fill_intent",[.transfer],3),
  ("intents.settlement_router.fill_intent",[.transfer,.transfer],3),
  ("launchpad.liquidity_executor.seed_liquidity",[.transfer],4),
  ("launchpad.liquidity_executor.seed_liquidity",[.transfer,.transfer],6),
  ("launchpad.liquidity_executor.seed_liquidity",[.transfer,.transfer,.transfer],4),
  ("launchpad.sale_factory.finalize_sale_activation",[.transfer],6),
  ("launchpad.sale_factory.finalize_sale_activation",[.transfer,.transfer],15),
  ("launchpad.sale_factory.finalize_sale_activation",[.transfer,.transfer,.transfer],20),
  ("launchpad.sale_factory.finalize_sale_activation",[.transfer,.transfer,.transfer,.transfer],15),
  ("launchpad.sale_factory.finalize_sale_activation",[.transfer,.transfer,.transfer,.transfer,.transfer],6),
  ("launchpad.sale_factory.seed_liquidity",[.transfer],5),
  ("launchpad.sale_factory.seed_liquidity",[.transfer,.transfer],10),
  ("launchpad.sale_factory.seed_liquidity",[.transfer,.transfer,.transfer],10),
  ("launchpad.sale_factory.seed_liquidity",[.transfer,.transfer,.transfer,.transfer],5),
  ("n3x.n3x_hub.burn_and_redeem",[.burn,.transfer],3),
  ("n3x.n3x_hub.burn_and_redeem",[.burn,.transfer,.transfer],3),
  ("n3x.n3x_hub.claim_fees",[.transfer],3),
  ("n3x.n3x_hub.claim_fees",[.transfer,.transfer],3),
  ("n3x.n3x_hub.deposit_and_mint",[.transfer,.mint],3),
  ("n3x.n3x_hub.deposit_and_mint",[.transfer,.transfer,.mint],3),
  ("options.factory.exercise_outperformance_position",[.transfer],2),
  ("options.factory.settle_expired_position",[.transfer],2),
  ("perps.perps_engine.modify_position",[.transfer],3),
  ("perps.perps_engine.modify_position",[.transfer,.transfer],3),
  ("perps.perps_engine.run_liquidation_pass",[.transfer],2),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer],4),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer,.transfer],8),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer,.transfer,.transfer],16),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer,.transfer,.transfer,.transfer],26),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer,.transfer,.transfer,.transfer,.transfer],22),
  ("perps.perps_engine.run_liquidation_pass",[.transfer,.transfer,.transfer,.transfer,.transfer,.transfer,.transfer],8)
]

end SoraSwap.SiteInventory
