"""Bind the cover settlement and lifecycle operations to CoverExecution.

The restricted token templates pin the mutating roots, guards and helpers.
Control values and roles come from the host. One lifecycle expiry is one
selected item, assuming valid live indexing, selection and atomic execution.
"""
from __future__ import annotations

import re
from string import Template

from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/cover/policy_manager.ko"
MODEL = ROOT / "formal/SoraSwap/CoverExecution.lean"
CUSTODY = ROOT / "formal/SoraSwap/StaleBalance.lean"

FIELDS = {
    "AssetDefinitionId": "SettlementAsset",
    "AccountId": "Owner Guardian Account OracleAuthority AutomationExecutor",
    "quantity": "ReserveBalance ReservedPayout PremiumCollected SettledPayouts MinPayout",
    "int": """Initialized LastPaidSlot WithdrawalOnly DefaultRequiredObservations OracleStaleSlots TermsConfigured
        MinPremiumRateBps MinTermSlots MaxTermSlots MinBreachDurationSlots MinRequiredObservations
        MinRangeWidthBps ObservationJobId AutomationCadence AutomationBacklogCap AutomationBacklog
        AutomationSafeMode LifecycleCadenceSlots LifecycleMaxItems LifecycleEnabled LifecycleNextSlot
        LifecycleCursor LifecycleLastSlot LifecycleLastProcessed NextPolicyId LivePolicyCount""",
    "StateMap<int, int>": """LivePolicyAt PolicyLiveIndex PolicyTermSlots PolicyBreachDurationSlots
        PolicyRequiredObservations PolicyStatus PolicyRegistrationSlot PolicyArmed PolicyBreachStartSlot
        PolicyBreachElapsedSlots PolicyObservationCount PolicyLastOracleSlot PolicyLastAttestationHash
        PolicyClaimableSlot""",
    "StateMap<int, AccountId>": "PolicyOwner",
    "StateMap<int, decimal>": "PolicyLowerBound PolicyUpperBound PolicyLastObservedPrice",
    "StateMap<int, quantity>": "PolicyPayoutAmount PolicyCoveredNotional PolicyPremiumPaid PolicyClaimPayout",
}


def expand(pattern: str) -> str:
    """Restore policy field names, fixed defaults and typed zero helpers."""
    def field(match):
        operation, name = match.groups()
        if operation == "set":
            return f"CoverPolicy{name}[policy_id]"
        default = {"read0": "0", "readD": "zero_decimal()", "readQ": "zero_quantity()"}[operation]
        return f"CoverPolicy{name}.get(policy_id).unwrap_or({default})"

    return (re.sub(r"\b(set|read0|readD|readQ)_([A-Z]\w*)", field, pattern)
            .replace("E::", "PolicyManagerError::").replace("caller()", "context::authority()")
            .replace("height()", "context::block_height()")
            .replace("zeroQ()", "zero_quantity()").replace("zeroD()", "zero_decimal()"))


def operators(source: str) -> dict[str, str]:
    words = reviewed_tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "PolicyManager", "{"] or words.count("const") != 1:
        raise ValueError("unexpected cover contract or constants")
    decl = words.index("const")
    if (words[decl:decl+4] != ["const", "int", "CLAIM_WINDOW_SLOTS", "="] or
            not words[decl+4].isdigit() or words[decl+5] != ";"):
        raise ValueError("unexpected claim window")
    fields = [tokens(f"state {kind} Cover{name};") for kind, names in FIELDS.items() for name in names.split()]
    offsets = [i for i, word in enumerate(words) if word == "state"]
    if len(offsets) != len(fields) or any(not any(words[i:i+len(row)] == row for i in offsets) for row in fields):
        raise ValueError("unexpected cover state layout")
    values = {"window": words[decl+4]}
    ops = {"==": "=", "!=": "≠", ">=": "≥", "<=": "≤", "<": "<", ">": ">", "+": "+", "-": "-"}
    checked = set()
    for fragment in OPERATIONS.split("\n\n"):
        expected = tokens(expand(fragment))
        index = 0 if expected[0] == "hajimari" else expected.index("fn") + 1
        name = expected[index]
        checked.add(name)
        if name not in table:
            raise ValueError(f"missing cover function {name}")
        # Locate the declaration, never a call in some other method.
        start = next(i for i, w in enumerate(words) if w == name and (not index or words[i-1] == "fn")) - index
        if table[name][0] != ("private" if expected[0] == "fn" else expected[0]):
            raise ValueError(f"changed visibility for {name}")
        for slot, word in zip(expected, words[start:start+len(expected)], strict=True):
            if slot.startswith("SLOT_"):
                value = ops.get(word)
                if value is None or values.setdefault(slot[5:], value) != value:
                    raise ValueError(f"unexpected {slot} in {name}")
            elif word != slot:
                raise ValueError(f"expected {slot} in {name}, got {word}")
    for name, (kind, _, body) in table.items():
        if name not in checked and (kind != "view" or "ledger" in body or
                                    checked.intersection(body) - {"assert_policy_exists", "cover_balance",
                                                                  "zero_decimal", "zero_quantity"}):
            raise ValueError(f"unreviewed cover operation {name}")
    return values


def project(source: str) -> str:
    return PROJECTION.substitute(operators(source))


def check(source: str, model: str, custody: str):
    values = operators(source)
    for text, count, template, name in ((model, 1, PROJECTION, "CoverExecution"),
                                        (custody, 2, RECORDED, "StaleBalance.Cover")):
        lean = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if (any(x in lean for x in ('"', '/-', '-/')) or lean.count("namespace Projection") != count or
                "\n" + template.substitute(values) + "\n" not in lean):
            raise ValueError(f"review cover operations against {name}.Projection")


# Every non-view declaration is matched in full, including authorization,
# ensures clauses, index guards and all paths that can close a reservation.
OPERATIONS = """fn zeroQ() -> quantity { let quantity zero = 0; return zero; }

fn zeroD() -> decimal { let decimal zero = 0; return zero; }

fn assert_owner() { require(CoverOwner SLOT_owner caller(), E::OwnerMismatch); }

fn assert_owner_or_guardian() {
    if CoverOwner == caller() {
        return;
    }
    require(CoverGuardian == caller(), E::GuardianMismatch);
}

fn assert_oracle_authority() {
    require(CoverOracleAuthority SLOT_oracle caller(), E::OracleAuthorityMismatch,);
}

fn assert_risk_on() {
    require(CoverWithdrawalOnly == 0, E::WithdrawalOnly); require(CoverAutomationSafeMode == 0, E::AutomationUnsafe);
    require(CoverAutomationBacklog SLOT_backlog CoverAutomationBacklogCap, E::AutomationUnsafe,);
}

fn assert_policy_exists(int policy_id) { require(CoverPolicyOwner.contains(policy_id), E::PolicyMissing); }

fn assert_policy_owner(int policy_id) {
    assert_policy_exists(policy_id: policy_id);
    require(CoverPolicyOwner.get(policy_id).unwrap_or(CoverOwner) SLOT_holder caller(), E::PolicyOwnerMismatch,);
}

fn move_asset(AccountId source, AccountId destination, quantity amount) {
    require(source SLOT_distinct destination, E::SelfTransfer);
    ledger::asset::transfer(source: source, destination: destination, asset_definition: CoverSettlementAsset, amount:
        amount,);
}

fn cover_balance() -> quantity {
    return ledger::asset::balance(account: CoverAccount, asset_definition: CoverSettlementAsset,);
}

fn track_live_policy(int policy_id) {
    let index = CoverLivePolicyCount SLOT_hired 1; CoverLivePolicyCount = index;
    CoverLivePolicyAt[index] = policy_id; set_LiveIndex = index;
}

fn close_policy(int policy_id, int status) {
    let payout = readQ_PayoutAmount; require(CoverReservedPayout SLOT_capacity payout, E::ReserveInvariant);
    CoverReservedPayout = CoverReservedPayout SLOT_released payout; let index = read0_LiveIndex;
    let last = CoverLivePolicyCount;
    require(index >= 1 && index <= last && CoverLivePolicyAt.get(index).unwrap_or(0) == policy_id, E::IndexCorrupt,);
    if index != last {
        let moved = CoverLivePolicyAt.get(last).unwrap_or(0); CoverLivePolicyAt[index] = moved;
        CoverPolicyLiveIndex[moved] = index;
    }
    CoverLivePolicyAt[last] = 0; set_LiveIndex = 0; CoverLivePolicyCount = last SLOT_removed 1; set_Status = status;
}

fn policy_expirable(int policy_id, int current_slot) -> bool {
    if read0_Status != 1 {
        return false;
    }
    let term_end = read0_RegistrationSlot + read0_TermSlots; if current_slot <= term_end + CoverOracleStaleSlots {
        return false;
    }
    if read0_ObservationCount == 0 {
        return true;
    }
    return current_slot SLOT_cutoff read0_LastOracleSlot + 2 * CoverOracleStaleSlots;
}

fn assert_reserve_backed() {
    require(cover_balance() SLOT_before CoverReservedPayout, E::InsufficientReserve);
}

fn reset_breach(int policy_id) {
    set_BreachStartSlot = 0; set_BreachElapsedSlots = 0; set_ObservationCount = 0;
}

fn apply_oracle_observation(int policy_id, decimal observed_price, int oracle_slot, int status_flags, int
    attestation_hash,) {
    assert_oracle_authority(); assert_policy_exists(policy_id: policy_id);
    require(read0_Status == 1, E::PolicyNotActive,); require(observed_price >= zeroD(), E::InvalidObservedPrice);
    require(status_flags == 0, E::InvalidStatusFlags); require(attestation_hash > 0, E::MissingAttestation);
    let current_slot = height(); require(oracle_slot >= 0 && current_slot >= oracle_slot, E::InvalidOracleSlot,);
    require(current_slot - oracle_slot SLOT_stale CoverOracleStaleSlots, E::OracleStale,);
    let registration_slot = read0_RegistrationSlot;
    require(oracle_slot SLOT_afterOpen registration_slot, E::ObservationNotAfterRegistration,);
    let prior_slot = CoverPolicyLastOracleSlot.get(policy_id).unwrap_or(-1);
    require(oracle_slot SLOT_newer prior_slot, E::OracleSlotReplay);
    let breached = observed_price SLOT_lower readD_LowerBound || observed_price SLOT_upper readD_UpperBound;
    if breached {
        let count = read0_ObservationCount; if count > 0 && oracle_slot - prior_slot SLOT_gap CoverOracleStaleSlots {
            let elapsed = read0_BreachElapsedSlots + (oracle_slot - prior_slot); set_BreachElapsedSlots = elapsed;
            set_ObservationCount = count + 1;
            if elapsed SLOT_since read0_BreachDurationSlots && count + 1 SLOT_enough read0_RequiredObservations {
                set_Status = 2; set_ClaimableSlot = current_slot;
            }
        } else {
            if read0_Armed == 1 && oracle_slot SLOT_inTerm registration_slot + read0_TermSlots {
                set_BreachStartSlot = oracle_slot; set_BreachElapsedSlots = 0; set_ObservationCount = 1;
            } else {
                reset_breach(policy_id: policy_id);
            }
        }
    } else {
        set_Armed = 1; reset_breach(policy_id: policy_id);
    }
    set_LastOracleSlot = oracle_slot; set_LastObservedPrice = observed_price;
    set_LastAttestationHash = attestation_hash;
}

fn pay_claim(int policy_id) -> quantity {
    require(read0_Status == 2, E::PolicyNotClaimable,);
    require(readQ_ClaimPayout SLOT_fresh zeroQ(), E::PolicyAlreadyClaimed,); let payout = readQ_PayoutAmount;
    require(payout SLOT_positive zeroQ(), E::InvalidPayout);
    require(CoverReserveBalance SLOT_booked payout, E::ReserveInvariant);
    CoverReserveBalance = CoverReserveBalance SLOT_debited payout; CoverLastPaidSlot = height();
    move_asset(source: CoverAccount, destination: CoverPolicyOwner.get(policy_id).expect(E::PolicyMissing), amount:
        payout,); close_policy(policy_id: policy_id, status: 3);
    CoverSettledPayouts = CoverSettledPayouts SLOT_settled payout; set_ClaimPayout = payout; return payout;
}

fn expire_policy_impl(int policy_id) {
    assert_policy_exists(policy_id: policy_id); require(read0_Status == 1, E::PolicyNotActive,);
    require(policy_expirable(policy_id: policy_id, current_slot: height()), E::PolicyLive,);
    close_policy(policy_id: policy_id, status: 4);
}

hajimari(AssetDefinitionId settlement_asset, AccountId cover_account, AccountId guardian, AccountId oracle_authority,
    int default_required_observations, int oracle_stale_slots,) {
    require(cover_account != caller(), E::InvalidAuthoritySeparation,);
    require(guardian != caller() && guardian != cover_account, E::InvalidAuthoritySeparation,);
    require(oracle_authority != caller() && oracle_authority != guardian && oracle_authority != cover_account,
        E::InvalidAuthoritySeparation,); require(default_required_observations > 0, E::InvalidRequiredObservations);
    require(oracle_stale_slots >= 0, E::InvalidOracleStaleSlots); CoverInitialized = 1; CoverOwner = caller();
    CoverGuardian = guardian; CoverAccount = cover_account; CoverSettlementAsset = settlement_asset;
    CoverWithdrawalOnly = 1; CoverOracleAuthority = oracle_authority;
    CoverDefaultRequiredObservations = default_required_observations; CoverOracleStaleSlots = oracle_stale_slots;
    CoverReserveBalance = zeroQ(); CoverLastPaidSlot = -1;
    CoverReservedPayout = zeroQ(); CoverPremiumCollected = zeroQ(); CoverSettledPayouts = zeroQ();
    CoverTermsConfigured = 0; CoverMinPremiumRateBps = 0; CoverMinTermSlots = 0; CoverMaxTermSlots = 0;
    CoverMinBreachDurationSlots = 0; CoverMinRequiredObservations = 0; CoverMinPayout = zeroQ();
    CoverMinRangeWidthBps = 0; CoverAutomationExecutor = caller(); CoverObservationJobId = 0;
    CoverAutomationCadence = 0; CoverAutomationBacklogCap = 0; CoverAutomationBacklog = 0;
    CoverAutomationSafeMode = 0; CoverLifecycleCadenceSlots = 1; CoverLifecycleMaxItems = 1;
    CoverLifecycleEnabled = 0; CoverLifecycleNextSlot = 0; CoverLifecycleCursor = 1; CoverLifecycleLastSlot = 0;
    CoverLifecycleLastProcessed = 0; CoverNextPolicyId = 1; CoverLivePolicyCount = 0;
}

kotoage fn enter_withdrawal_only() authorize(Admin) { assert_owner_or_guardian(); CoverWithdrawalOnly = 1; }

kotoage fn exit_withdrawal_only() authorize(Admin) { assert_owner(); CoverWithdrawalOnly = 0; }

kotoage fn configure_oracle_authority(AccountId oracle_authority) authorize(Admin) {
    assert_owner();
    require(oracle_authority != CoverOwner && oracle_authority != CoverGuardian && oracle_authority != CoverAccount,
        E::InvalidAuthoritySeparation,); CoverOracleAuthority = oracle_authority;
}

kotoage fn configure_oracle_stale_slots(int stale_slots) authorize(Admin) {
    assert_owner(); require(stale_slots >= 1, E::InvalidOracleStaleSlots);
    require(CoverLivePolicyCount == 0 || stale_slots >= CoverOracleStaleSlots, E::OracleStaleSlotsShrinkWhileLive,);
    CoverOracleStaleSlots = stale_slots;
}

kotoage fn configure_product_terms(int min_premium_rate_bps, int min_term_slots, int max_term_slots, int
    min_breach_duration_slots, int min_required_observations, quantity min_payout, int min_range_width_bps,)
    authorize(Admin) {
    assert_owner(); require(min_premium_rate_bps >= 1 && min_premium_rate_bps <= 10_000, E::InvalidPolicyTerms,);
    require(min_term_slots >= 2 && max_term_slots >= min_term_slots, E::InvalidPolicyTerms,);
    require(min_breach_duration_slots >= 1 && min_breach_duration_slots <= max_term_slots, E::InvalidPolicyTerms,);
    require(min_required_observations >= 1 && min_required_observations <= 64, E::InvalidPolicyTerms,);
    require(min_payout > zeroQ(), E::InvalidPolicyTerms);
    require(min_range_width_bps >= 1 && min_range_width_bps <= 10_000, E::InvalidPolicyTerms,);
    CoverMinPremiumRateBps = min_premium_rate_bps; CoverMinTermSlots = min_term_slots;
    CoverMaxTermSlots = max_term_slots; CoverMinBreachDurationSlots = min_breach_duration_slots;
    CoverMinRequiredObservations = min_required_observations; CoverMinPayout = min_payout;
    CoverMinRangeWidthBps = min_range_width_bps; CoverTermsConfigured = 1;
}

kotoage fn sync_automation(AccountId executor, int job_id, int cadence_slots, int backlog_cap, int safe_mode,)
    authorize(Admin) {
    assert_owner(); require(job_id >= 0, E::InvalidJobId); require(cadence_slots >= 0, E::InvalidCadence);
    require(backlog_cap >= 0, E::InvalidBacklogCap); require(safe_mode == 0 || safe_mode == 1, E::InvalidSafeMode);
    CoverAutomationExecutor = executor;
    CoverObservationJobId = job_id; CoverAutomationCadence = cadence_slots; CoverAutomationBacklogCap = backlog_cap;
    CoverAutomationSafeMode = safe_mode;
}

kotoage fn heartbeat(int current_backlog, int safe_mode) authorize(Entry) {
    require(caller() == CoverOwner || caller() == CoverAutomationExecutor, E::OwnerMismatch,);
    require(current_backlog >= 0, E::InvalidBacklog);
    require(safe_mode == 0 || safe_mode == 1, E::InvalidSafeMode); CoverAutomationBacklog = current_backlog;
    CoverAutomationSafeMode = safe_mode;
}

kotoage fn configure_trigger_lifecycle(int cadence_slots, int max_items_per_tick, int enabled,) authorize(AssetOps) {
    assert_owner(); require(cadence_slots > 0, E::InvalidCadence);
    require(max_items_per_tick > 0 && max_items_per_tick <= 16, E::InvalidMaxItems,);
    require(enabled == 0 || enabled == 1, E::InvalidEnabled); CoverLifecycleCadenceSlots = cadence_slots;
    CoverLifecycleMaxItems = max_items_per_tick; CoverLifecycleEnabled = enabled;
    CoverLifecycleNextSlot = height() + cadence_slots;
    ledger::trigger::set_enabled(trigger: Name::parse("soraswap_cover_lifecycle_tick"), enabled: enabled == 1,);
}

kotoage fn fund_reserve(quantity amount) authorize(AssetOps) {
    require(amount > zeroQ(), E::InvalidPayout);
    move_asset(source: caller(), destination: CoverAccount, amount: amount);
    CoverReserveBalance = CoverReserveBalance SLOT_credited amount;
}

kotoage fn withdraw_surplus(AccountId recipient, quantity amount) authorize(AssetOps) {
    assert_owner(); require(amount > zeroQ(), E::InvalidPayout);
    let balance = cover_balance(); var recorded = CoverReserveBalance;
    if CoverLastPaidSlot SLOT_unpaid height() && balance SLOT_outside recorded {
        recorded = balance;
    }
    let required = CoverReservedPayout + amount;
    require(recorded SLOT_known required && balance SLOT_cash required, E::InsufficientReserve,);
    move_asset(source: CoverAccount, destination: recipient, amount: amount);
    CoverReserveBalance = recorded SLOT_debited amount; CoverLastPaidSlot = height();
}

kotoage fn register_policy(decimal lower_bound, decimal upper_bound, quantity payout_amount, int term_slots, int
    breach_duration_slots, int required_observations, quantity covered_notional, quantity premium_paid,)
    authorize(AssetOps) -> int {
    assert_risk_on(); require(CoverTermsConfigured == 1, E::TermsNotConfigured);
    require(CoverOracleStaleSlots >= 1, E::InvalidOracleStaleSlots);
    require(lower_bound >= zeroD() && upper_bound > lower_bound, E::InvalidBounds,); let decimal bps_scale = 10_000;
    require((upper_bound - lower_bound) * bps_scale SLOT_width upper_bound * decimal::from_int(value:
        CoverMinRangeWidthBps), E::RangeTooNarrow,);
    require(payout_amount SLOT_minPay CoverMinPayout, E::InvalidPayout);
    let definition = ledger::query::asset_definition(CoverSettlementAsset).expect(E::InvalidPayout);
    require(payout_amount.div_round(divisor: 1, scale: definition.numeric_scale.unwrap_or(28), mode: Rounding::floor)
        SLOT_aligned payout_amount, E::InvalidPayout,); require(covered_notional > zeroQ(), E::InvalidNotional);
    require(term_slots SLOT_term CoverMinTermSlots && term_slots <= CoverMaxTermSlots, E::InvalidTermSlots,);
    require(breach_duration_slots >= CoverMinBreachDurationSlots && breach_duration_slots SLOT_duration term_slots,
        E::InvalidBreachDuration,);
    require(required_observations SLOT_required CoverMinRequiredObservations && required_observations <= 64,
        E::InvalidRequiredObservations,);
    require(decimal::from_quantity(value: premium_paid) * bps_scale SLOT_price decimal::from_quantity(value:
        payout_amount) * decimal::from_int(value: CoverMinPremiumRateBps), E::InvalidPremium,);
    require(CoverLivePolicyCount SLOT_live 64, E::PolicyLimit); assert_reserve_backed();
    let next_reserved = CoverReservedPayout SLOT_reserve payout_amount;
    let next_balance = CoverReserveBalance SLOT_credited premium_paid;
    require(next_balance SLOT_covered next_reserved && cover_balance() + premium_paid SLOT_after next_reserved,
        E::InsufficientReserve,);
    let policy_id = CoverNextPolicyId; CoverNextPolicyId = policy_id SLOT_policy 1;
    move_asset(source: caller(), destination: CoverAccount, amount: premium_paid);
    CoverReserveBalance = next_balance; CoverReservedPayout = next_reserved; CoverPremiumCollected = CoverPremiumCollected SLOT_premium premium_paid;
    track_live_policy(policy_id: policy_id); set_Owner = caller(); set_LowerBound = lower_bound;
    set_UpperBound = upper_bound; set_PayoutAmount = payout_amount; set_TermSlots = term_slots;
    set_BreachDurationSlots = breach_duration_slots; set_RequiredObservations = required_observations;
    set_CoveredNotional = covered_notional; set_PremiumPaid = premium_paid; set_Status = 1;
    set_RegistrationSlot = height(); set_Armed = 0; set_BreachStartSlot = 0; set_BreachElapsedSlots = 0;
    set_ObservationCount = 0; set_LastOracleSlot = -1; set_LastObservedPrice = zeroD(); set_LastAttestationHash = 0;
    set_ClaimPayout = zeroQ(); set_ClaimableSlot = 0; return policy_id;
}

kotoage fn record_observation(int policy_id, decimal observed_price, int oracle_slot, int status_flags, int
    attestation_hash,) authorize(Entry) {
    apply_oracle_observation(policy_id: policy_id, observed_price: observed_price, oracle_slot: oracle_slot,
        status_flags: status_flags, attestation_hash: attestation_hash,);
}

kotoage fn route_claim(int policy_id) authorize(AssetOps) -> quantity {
    assert_policy_owner(policy_id: policy_id); require(read0_Status == 2, E::PolicyNotClaimable,);
    require(cover_balance() SLOT_route readQ_PayoutAmount, E::InsufficientReserve,);
    return pay_claim(policy_id: policy_id);
}

kotoage fn push_claim(int policy_id) authorize(AssetOps) -> quantity {
    assert_policy_exists(policy_id: policy_id); require(read0_Status == 2, E::PolicyNotClaimable,);
    require(height() SLOT_height read0_ClaimableSlot + CLAIM_WINDOW_SLOTS, E::ClaimWindowOpen,);
    return pay_claim(policy_id: policy_id);
}

kotoage fn expire_policy(int policy_id) authorize(Entry) { expire_policy_impl(policy_id: policy_id); }

kotoage fn native_lifecycle_tick() authorize(AssetOps) {
    if CoverInitialized == 0 || CoverLifecycleEnabled == 0 {
        return;
    }
    let current_slot = height(); if CoverLifecycleNextSlot > 0 && current_slot < CoverLifecycleNextSlot {
        return;
    }
    var budget = CoverLifecycleMaxItems; if budget > CoverLivePolicyCount {
        budget = CoverLivePolicyCount;
    }
    var processed = 0; var cursor = CoverLifecycleCursor;
    if cursor < 1 || cursor > CoverLivePolicyCount {
        cursor = 1;
    }
    let first = cursor;
    for _step in range(64) {
        if processed < budget {
            if cursor > CoverLivePolicyCount {
                cursor = 1;
            }
            let policy_id = CoverLivePolicyAt.get(cursor).unwrap_or(0);
            require(CoverPolicyOwner.contains(policy_id), E::IndexCorrupt);
            if policy_expirable(policy_id: policy_id, current_slot: current_slot) {
                let tail_seen = cursor < first && CoverLivePolicyCount >= first;
                close_policy(policy_id: policy_id, status: 4);
                if tail_seen {
                    cursor = cursor + 1;
                }
            } else {
                cursor = cursor + 1;
            }
            processed = processed + 1;
        }
    }
    if cursor > CoverLivePolicyCount {
        cursor = 1;
    }
    CoverLifecycleCursor = cursor; CoverLifecycleLastSlot = current_slot; CoverLifecycleLastProcessed = processed;
    CoverLifecycleNextSlot = current_slot + CoverLifecycleCadenceSlots;
}"""


PROJECTION = Template("""structure Config (n : Nat) where
  owner : Fin n
  vault : Fin n
  asset : Asset
  tick : Nat

structure Controls (n : Nat) where
  oracle : Fin n
  stale : Nat
  withdrawalOnly : Bool
  safeMode : Bool
  backlog : Nat
  cap : Nat
  configured : Bool
  rate : Nat
  minTerm : Nat
  maxTerm : Nat
  minDuration : Nat
  minCount : Nat
  minPayout : Nat
  width : Nat

structure Terms where
  lower : Int
  upper : Int
  payout : Nat
  term : Nat
  duration : Nat
  required : Nat
  notional : Nat
  premium : Nat

structure Observation where
  price : Int
  slot : Nat
  flags : Int
  attestation : Int

structure Progress where
  armed : Bool
  start : Nat
  elapsed : Nat
  count : Nat
  last : Int
  price : Int
  attestation : Int

structure Ticket (n : Nat) where
  owner : Fin n
  terms : Terms
  opened : Nat
  status : Nat
  track : Progress
  ready : Nat
  paid : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  book : List (Ticket n)
  reserved : Nat
  live : Nat
  premiums : Nat
  settled : Nat

inductive Call (n : Nat)
  | fund (q : Nat)
  | withdraw (recipient : Fin n) (q : Nat)
  | buy (terms : Terms)
  | observe (id : Nat) (o : Observation)
  | claim (id : Nat) (push : Bool)
  | expire (id : Nat)

namespace Projection

def initial (l : Ledger.State n) : State n := ⟨l, [], 0, 0, 0, 0⟩

def nextId (s : State n) := s.book.length $policy 1

def lookup (s : State n) (id : Nat) :=
  if id > 0 then s.book[id - 1]? else none

def cash (c : Config n) (s : State n) := s.ledger.balance c.asset c.vault

def move (c : Config n) (auth : Admit n) (s : State n) (src dst : Fin n) (q : Nat) :=
  if src $distinct dst then step auth s.ledger ⟨c.asset, .transfer src dst q⟩ else none

def issue (actor : Fin n) (now : Nat) (a : Terms) : Ticket n :=
  ⟨actor, a, now, 1, ⟨false, 0, 0, 0, -1, 0, 0⟩, 0, 0⟩

abbrev eligible (c : Config n) (k : Controls n) (a : Terms) :=
  k.withdrawalOnly = false ∧ k.safeMode = false ∧ k.backlog $backlog k.cap ∧
  k.configured = true ∧ k.stale ≥ 1 ∧ a.lower ≥ 0 ∧ a.upper > a.lower ∧
  (a.upper - a.lower) * 10000 $width a.upper * k.width ∧ a.payout $minPay k.minPayout ∧
  a.payout / c.tick * c.tick $aligned a.payout ∧ a.notional > 0 ∧
  a.term $term k.minTerm ∧ a.term ≤ k.maxTerm ∧ a.duration ≥ k.minDuration ∧
  a.duration $duration a.term ∧ a.required $required k.minCount ∧ a.required ≤ 64

abbrev accepted (k : Controls n) (actor : Fin n) (now : Nat) (x : Ticket n) (o : Observation) :=
  k.oracle $oracle actor ∧ x.status = 1 ∧ o.price ≥ 0 ∧ o.flags = 0 ∧ o.attestation > 0 ∧
  now ≥ o.slot ∧ now - o.slot $stale k.stale ∧ o.slot $afterOpen x.opened ∧ (o.slot : Int) $newer x.track.last

abbrev breached (x : Ticket n) (o : Observation) :=
  o.price $lower x.terms.lower ∨ o.price $upper x.terms.upper

abbrev continuing (k : Controls n) (x : Ticket n) (o : Observation) :=
  x.track.count > 0 ∧ (o.slot : Int) - x.track.last $gap k.stale

def advance (k : Controls n) (x : Ticket n) (o : Observation) : Progress :=
  let p : Progress := ⟨x.track.armed, 0, 0, 0, o.slot, o.price, o.attestation⟩
  if breached x o then
    if continuing k x o then
      { p with
        start := x.track.start, count := x.track.count + 1,
        elapsed := x.track.elapsed + ((o.slot : Int) - x.track.last).toNat }
    else if x.track.armed ∧ o.slot $inTerm x.opened + x.terms.term then
      { p with start := o.slot, count := 1 }
    else p
  else { p with armed := true }

abbrev mature (k : Controls n) (x : Ticket n) (o : Observation) :=
  breached x o ∧ continuing k x o ∧
    (advance k x o).elapsed $since x.terms.duration ∧ (advance k x o).count $enough x.terms.required

def record (k : Controls n) (now : Nat) (x : Ticket n) (o : Observation) :=
  if mature k x o then { x with status := 2, ready := now, track := advance k x o }
  else { x with track := advance k x o }

abbrev expirable (k : Controls n) (now : Nat) (x : Ticket n) :=
  x.status = 1 ∧ now > x.opened + x.terms.term + k.stale ∧
    (x.track.count = 0 ∨ (now : Int) $cutoff x.track.last + 2 * (k.stale : Int))

abbrev authorized (c : Config n) (s : State n) (actor : Fin n) (now : Nat) (x : Ticket n) (push : Bool) :=
  if push then now $height x.ready + $window else x.owner $holder actor ∧ cash c s $route x.terms.payout

def close (s : State n) (id : Nat) (x : Ticket n) (paid : Bool) (out : Ledger.State n) : State n :=
  let q := x.terms.payout
  let y := if paid then { x with status := 3, paid := q } else { x with status := 4 }
  { s with
    ledger := out, book := s.book.set (id - 1) y, reserved := s.reserved $released q,
    live := s.live $removed 1, settled := if paid then s.settled $settled q else s.settled }

def execute (c : Config n) (k : Controls n) (auth : Admit n) (s : State n)
    (actor : Fin n) (now : Nat) : Call n → Option (State n)
  | .fund q =>
    if q > 0 then
      (move c auth s actor c.vault q).map fun out => { s with ledger := out }
    else none
  | .withdraw dst q =>
    if c.owner $owner actor ∧ q > 0 ∧ cash c s $cash s.reserved + q then
      (move c auth s c.vault dst q).map fun out => { s with ledger := out }
    else none
  | .buy a =>
    if eligible c k a ∧ a.premium * 10000 $price a.payout * k.rate ∧ s.live $live 64 ∧
        cash c s $before s.reserved ∧ cash c s + a.premium $after s.reserved + a.payout then
      (move c auth s actor c.vault a.premium).map fun out =>
        { s with
          ledger := out, book := s.book ++ [issue actor now a], live := s.live $hired 1,
          reserved := s.reserved $reserve a.payout, premiums := s.premiums $premium a.premium }
    else none
  | .observe id o => (lookup s id).bind fun x =>
    if accepted k actor now x o then
      some { s with book := s.book.set (id - 1) (record k now x o) }
    else none
  | .claim id push => (lookup s id).bind fun x =>
    if authorized c s actor now x push ∧ x.status = 2 ∧ x.paid $fresh 0 ∧
        x.terms.payout $positive 0 ∧ s.reserved $capacity x.terms.payout then
      (move c auth s c.vault x.owner x.terms.payout).map fun out => close s id x true out
    else none
  | .expire id => (lookup s id).bind fun x =>
    if expirable k now x ∧ s.reserved $capacity x.terms.payout then
      some (close s id x false s.ledger)
    else none

def applyCall (c : Config n) (k : Controls n) (auth : Admit n) (s : State n)
    (actor : Fin n) (now : Nat) (call : Call n) :=
  (execute c k auth s actor now call).getD s

end Projection""")


# The recorded reserve, with every balance read fixed for the transaction.
RECORDED = Template("""namespace Projection

def adopted (seen : Nat) (slot : Int) (b : Book) : Nat :=
  if b.paid $unpaid slot ∧ seen $outside b.recorded then seen else b.recorded

def step (seen : Nat) (slot : Int) (b : Book) : Call → Option Book
  | .gift q => some { b with held := b.held + q }
  | .fund q => some { b with held := b.held + q, recorded := b.recorded $credited q }
  | .buy premium payout =>
    if b.recorded $credited premium $covered b.reserved $reserve payout ∧ seen + premium $after b.reserved $reserve payout then
      some { b with
        held := b.held + premium, recorded := b.recorded $credited premium, reserved := b.reserved $reserve payout }
    else none
  | .claim payout =>
    if b.recorded $booked payout ∧ b.reserved $capacity payout then
      some ⟨b.held - payout, b.recorded $debited payout, b.reserved $released payout, slot⟩
    else none
  | .expire payout =>
    if b.reserved $capacity payout then some { b with reserved := b.reserved $released payout } else none
  | .withdraw q =>
    if adopted seen slot b $known b.reserved + q ∧ seen $cash b.reserved + q then
      some ⟨b.held - q, adopted seen slot b $debited q, b.reserved, slot⟩
    else none

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text(), CUSTODY.read_text())
    print("Cover reserve transfers, registration, maturity, payout and expiry match the Lean projection")
