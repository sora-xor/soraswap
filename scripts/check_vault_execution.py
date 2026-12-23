"""Bind the three VaultManager asset calls to VaultExecution.Projection.

Assume one registered vault, correct configuration, effective delay, consistent
request records and their global freshness projection. The host checks ledger
admission. Quantities are nonnegative multiples of 10^-28 and arithmetic fits.
"""
from __future__ import annotations

import re
from string import Template

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/vaults/manager.ko"
MODEL = ROOT / "formal/SoraSwap/VaultExecution.lean"
VAULT = ROOT / "formal/SoraSwap/Vault.lean"


def project(source: str) -> str:
    words = reviewed_tokens(source)
    if words[:3] != ["seiyaku", "VaultManager", "{"]:
        raise ValueError("unexpected vault contract")
    table = declarations(words)
    values = {}
    checked = set()
    choices = {
        "op": {">": ">", "<": "<", ">=": "≥", "<=": "≤", "==": "=", "!=": "≠", "+": "+", "-": "-"},
        "status": {"1": "waiting", "2": "paid", "3": "ready"},
        "asset": {"underlying_asset": "underlying", "share_asset": "share"},
    }

    def read(match):
        key = "vault_id" if match[1].startswith("Vault") else "request_id"
        return f"{match[1]}.get(key: {key}).unwrap_or(default: 0)"

    def body(signature, pattern, role=None):
        name = signature.partition("(")[0]
        kind = ("kotoage", role[0].lower() + role[1:]) if role else ("private", "initializer")
        if table.get(name, ())[:2] != kind:
            raise ValueError(f"unexpected vault authority for {name}")
        checked.add(name)
        header = "fn " + signature + (f" authorize({role})" if role else "") + "{"
        expected = tokens(re.sub(r"@(\w+)", read, header + pattern).replace("E::", "VaultError::"))
        start = next(i for i, w in enumerate(words) if w == "fn" and words[i+1] == name)
        actual = words[start:start+len(expected)]
        if len(actual) != len(expected) or words[start+len(expected):start+len(expected)+1] != ["}"]:
            raise ValueError(f"review the signature or body of {name}")
        for slot, word in zip(expected, actual, strict=True):
            if slot.startswith("SLOT_"):
                group, field = slot[5:].split("_", 1)
                value = choices[group].get(word)
                if value is None or values.setdefault(field, value) != value:
                    raise ValueError(f"unexpected {field} in {name}")
            elif word != slot:
                raise ValueError(f"expected {slot} in {name}, got {word}")

    constants = tokens("const int DEFAULT_REDEEM_DELAY_SLOTS = 1; const int MAX_REDEEM_DELAY_SLOTS = 1000000;")
    if sum(words[i:i+len(constants)] == constants for i, w in enumerate(words) if w == "const") != 1:
        raise ValueError("review the vault delay bounds")
    # Initial index and trigger fields are observable in the first lifecycle pass.
    init = tokens("""
        hajimari() {
            NextRequestIndex = 1;
            VaultLifecycleCadenceSlots = 0;
            VaultLifecycleMaxItems = 16;
            VaultLifecycleEnabled = 0;
            VaultLifecycleNextSlot = 0;
            VaultLifecycleCursor = 1;
            VaultLifecycleLastSlot = 0;
            VaultLifecycleLastProcessed = 0;
        }
        trigger soraswap_vault_lifecycle_tick -> native_lifecycle_tick {
            on time schedule(start_ms: 100000, period_ms: 120000);
            repeats indefinitely;
            metadata { tag: "soraswap"; "module": "vaults.manager"; __enabled: false; }
        }
    """)
    if (table.get("hajimari", ())[:2] != ("hajimari", "initializer") or
            words.count("hajimari") != 1 or
            words[words.index("hajimari"):words.index("hajimari") + len(init)] != init):
        raise ValueError("review the initial vault directory and lifecycle trigger")
    checked.add("hajimari")
    body("configure_trigger_lifecycle(int cadence_slots, int max_items_per_tick, int enabled,)", """
        require(cadence_slots >= 0, E::InvalidCadence);
        require(max_items_per_tick > 0 && max_items_per_tick <= 16, E::InvalidMaxItems);
        require(enabled == 0 || enabled == 1, E::InvalidEnabledFlag);
        if enabled == 1 { require(cadence_slots > 0, E::InvalidCadence); }
        VaultLifecycleCadenceSlots = cadence_slots;
        VaultLifecycleMaxItems = max_items_per_tick;
        VaultLifecycleEnabled = enabled;
        VaultLifecycleNextSlot = context::block_height() + cadence_slots;
        ledger::trigger::set_enabled(
            trigger: Name::parse("soraswap_vault_lifecycle_tick"), enabled: enabled == 1,);""", "Admin")
    body("register_vault(Name vault_id, AssetDefinitionId underlying_asset, AssetDefinitionId share_asset, "
         "AccountId custody_account, int strategy_code, int async_redeem,)", """
        require(!VaultOwner.contains(key: vault_id), E::VaultAlreadyExists);
        require(strategy_code >= 0, E::InvalidStrategy);
        require(async_redeem == 0 || async_redeem == 1, E::InvalidAsyncFlag);
        require(!VaultByShareAsset.contains(key: share_asset), E::ShareAssetAlreadyBound);
        require(share_asset != underlying_asset &&
            UnderlyingAssetVaultCount.get(key: share_asset).unwrap_or(default: 0) == 0,
            E::ShareAssetIsUnderlying,);
        VaultByShareAsset[share_asset] = vault_id;
        UnderlyingAssetVaultCount[underlying_asset] = UnderlyingAssetVaultCount
            .get(key: underlying_asset).unwrap_or(default: 0) + 1;
        VaultOwner[vault_id] = context::authority();
        VaultUnderlyingAsset[vault_id] = underlying_asset;
        VaultShareAsset[vault_id] = share_asset;
        VaultCustodyAccount[vault_id] = custody_account;
        VaultStrategyCode[vault_id] = strategy_code;
        VaultAsyncRedeem[vault_id] = async_redeem;
        VaultTotalAssets[vault_id] = 0;
        VaultTotalShares[vault_id] = 0;
        VaultPendingAssets[vault_id] = 0;""", "Admin")
    body("assert_vault_exists(Name vault_id)", "require(VaultOwner.contains(key: vault_id), E::VaultMissing);")
    body("assert_request_owner(Name request_id)", """
        require(RequestOwner.contains(key: request_id), E::RequestMissing);
        let owner = RequestOwner.get(key: request_id).unwrap_or(default: context::authority());
        require(owner SLOT_op_owner context::authority(), E::RequestOwnerMismatch);""")
    body("assert_shares_issued_by_vault(AssetDefinitionId _ share_asset, quantity _ issued)", """
        let definition = ledger::query::asset_definition(share_asset).expect(E::IncompleteVaultConfiguration);
        require(definition.total_quantity <= issued, E::UnbackedShareSupply);""")
    body("redeem_delay(Name vault_id) -> int", """
        if @VaultAsyncRedeem == 0 { return 0; }
        return VaultRedeemDelaySlots.get(key: vault_id).unwrap_or(default: DEFAULT_REDEEM_DELAY_SLOTS);""")
    body("set_redeem_delay(Name vault_id, int delay_slots)", """
        assert_vault_exists(vault_id: vault_id);
        require(VaultOwner.get(key: vault_id).unwrap_or(default: context::authority())
            == context::authority(), E::VaultOwnerMismatch,);
        require(@VaultAsyncRedeem == 1 && delay_slots >= 1 && delay_slots <= MAX_REDEEM_DELAY_SLOTS,
            E::InvalidRedeemDelay,);
        VaultRedeemDelaySlots[vault_id] = delay_slots;""", "Admin")

    # The reviewed proof clauses are pinned separately at their exact positions.
    caller = "context::authority()"
    underlying = "let underlying_asset = VaultUnderlyingAsset.get(key: vault_id).expect(E::IncompleteVaultConfiguration);"
    shares = "let share_asset = VaultShareAsset.get(key: vault_id).expect(E::IncompleteVaultConfiguration);"
    custody = "let custody_account = VaultCustodyAccount.get(key: vault_id).expect(E::IncompleteVaultConfiguration);"
    body("deposit(Name vault_id, quantity amount)", f"""
        assert_vault_exists(vault_id: vault_id);
        require(amount SLOT_op_deposit 0, E::InvalidDeposit);
        {underlying} {shares} {custody}
        require({caller} SLOT_op_other custody_account, E::SelfTransfer);
        assert_shares_issued_by_vault(share_asset, @VaultTotalShares);
        ledger::asset::transfer(source: {caller}, destination: custody_account,
            asset_definition: SLOT_asset_pay, amount: amount,);
        ledger::asset::mint(account: {caller}, asset_definition: SLOT_asset_mint, amount: amount,);
        VaultTotalAssets[vault_id] = @VaultTotalAssets SLOT_op_assets amount;
        VaultTotalShares[vault_id] = @VaultTotalShares SLOT_op_shares amount;""",
        "AssetOps")
    body("request_redeem(Name vault_id, Name request_id, quantity shares)", f"""
        assert_vault_exists(vault_id: vault_id);
        require(!RequestOwner.contains(key: request_id), E::RequestAlreadyExists);
        require(shares SLOT_op_request 0, E::InvalidShares);
        let total_shares = @VaultTotalShares;
        require(total_shares SLOT_op_enough shares, E::InsufficientShares);
        let underlying = VaultUnderlyingAsset.get(key: vault_id).expect(E::IncompleteVaultConfiguration);
        let definition = ledger::query::asset_definition(underlying).expect(E::IncompleteVaultConfiguration);
        require(shares.div_round(divisor: 1, scale: definition.numeric_scale.unwrap_or(28), mode: Rounding::floor)
            SLOT_op_aligned shares, E::InvalidAssetPrecision,);
        {shares}
        ledger::asset::burn(account: {caller}, asset_definition: SLOT_asset_burn, amount: shares,);
        VaultTotalShares[vault_id] = total_shares SLOT_op_burnShares shares;
        VaultTotalAssets[vault_id] = @VaultTotalAssets SLOT_op_burnAssets shares;
        VaultPendingAssets[vault_id] = @VaultPendingAssets SLOT_op_reserve shares;
        RequestOwner[request_id] = {caller}; RequestVault[request_id] = vault_id;
        RequestShares[request_id] = shares;
        RequestClaimSlot[request_id] = context::block_height() SLOT_op_due redeem_delay(vault_id: vault_id);
        RequestStatus[request_id] = SLOT_status_open;
        let index = NextRequestIndex; NextRequestIndex = index + 1; RequestByIndex[index] = request_id;""",
        "AssetOps")
    body("claim_redeem(Name request_id)", f"""
        assert_request_owner(request_id: request_id);
        let status = @RequestStatus;
        require(status == SLOT_status_first || status == SLOT_status_second, E::RequestNotOpen);
        if status == SLOT_status_delayed {{
            require(context::block_height() SLOT_op_mature @RequestClaimSlot, E::ClaimNotReady,);
        }}
        require(RequestVault.contains(key: request_id), E::RequestMissing);
        let vault_id = RequestVault.get(key: request_id).unwrap_or(default: request_id);
        let shares = @RequestShares;
        {underlying} {custody}
        ledger::asset::transfer(source: custody_account, destination: {caller},
            asset_definition: SLOT_asset_payout, amount: shares,);
        VaultPendingAssets[vault_id] = @VaultPendingAssets SLOT_op_release shares;
        RequestStatus[request_id] = SLOT_status_paid;""",
        "AssetOps")
    # This tick is the only route to the ready tag exempt from the slot
    # test at claim time. The host supplies the invocation and block height.
    body("native_lifecycle_tick()", """
        if VaultLifecycleEnabled == 0 { return; }
        let current_slot = context::block_height();
        if VaultLifecycleNextSlot > 0 && current_slot < VaultLifecycleNextSlot { return; }
        var int processed = 0; var int index = VaultLifecycleCursor;
        if index <= 0 || index >= NextRequestIndex { index = 1; }
        for _step in range(16) {
            if processed >= VaultLifecycleMaxItems || index >= NextRequestIndex { break; }
            if let Option::some(request_id) = RequestByIndex.get(key: index) {
                if @RequestStatus == 1 && current_slot >= @RequestClaimSlot { RequestStatus[request_id] = 3; }
            }
            processed = processed + 1; index = index + 1;
        }
        if index >= NextRequestIndex { index = 1; }
        VaultLifecycleCursor = index; VaultLifecycleLastSlot = current_slot;
        VaultLifecycleLastProcessed = processed;
        VaultLifecycleNextSlot = current_slot + VaultLifecycleCadenceSlots;""", "Entry")
    records = {"RequestOwner", "RequestVault", "RequestShares", "RequestClaimSlot", "RequestStatus",
               "RequestByIndex", "VaultRedeemDelaySlots"}
    for name, (kind, _, other) in table.items():
        if name in checked:
            continue
        if kind != "view":
            raise ValueError(f"review the new vault operation {name}")
        for i, token in enumerate(other):
            if token in records and other[i+1:i+3] not in ([".", "get"], [".", "contains"]):
                raise ValueError(f"unreviewed {token} access in {name}")
            if other[i:i+4] == ["ledger", "::", "asset", "::"]:
                raise ValueError(f"unreviewed ledger operation in {name}")
    return PROJECTION.substitute(values)


PROJECTION = Template("""namespace Projection

def execute (c : Config n) (auth : Ledger.Admit n) (s : State n m) (a : Fin n) :
    Call m → Option (Event n m × State n m)
  | .deposit q => do
    guard (q $deposit 0 ∧ a $other c.custody)
    let mid ← Ledger.step auth s.ledger ⟨c.$pay, .transfer a c.custody q⟩
    let out ← Ledger.step auth mid ⟨c.$mint, .mint a q⟩
    return (.deposit a q, { s with
      ledger := out, assets := s.assets $assets q, shares := s.shares $shares q })
  | .request id q => do
    guard (s.request id |>.isNone)
    guard (q $request 0 ∧ s.shares $enough q ∧ q / quantum c * quantum c $aligned q)
    let out ← Ledger.step auth s.ledger ⟨c.$burn, .burn a q⟩
    return (.request a id q, { s with
      ledger := out, shares := s.shares $burnShares q, assets := s.assets $burnAssets q,
      pending := s.pending $reserve q,
      request := fun i => if i = id then some ⟨a,q,s.slot $due s.delay⟩ else s.request i,
      status := fun i => if i = id then .$open else s.status i })
  | .claim id => do
    let r ← s.request id
    guard (r.owner $owner a ∧ (s.status id = .$first ∨ s.status id = .$second) ∧
      (s.status id = .$delayed → s.slot $mature r.due))
    let out ← Ledger.step auth s.ledger ⟨c.$payout, .transfer c.custody a r.amount⟩
    return (.claim a id r.amount, { s with
      ledger := out, pending := s.pending $release r.amount,
      status := fun i => if i = id then .$paid else s.status i })

end Projection""")


def check(source: str, model: str):
    def code(text):
        text = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if any(marker in text for marker in ('"', '/-', '-/')):
            raise ValueError("unexpected literal or comment in vault model")
        return text

    lean = code(model)
    if lean.count("namespace Projection") != 1 or "\n" + project(source) + "\n" not in lean:
        raise ValueError("review vault execution against VaultExecution.Projection")
    if (lean.count("def commit ") != 1 or """
def commit (c : Config n) (auth : Ledger.Admit n) (s : State n m)
    (a : Fin n) (call : Call m) : State n m :=
  ((execute c auth s a call).map Prod.snd).getD s

theorem committed """ not in lean):
        raise ValueError("review committed outcome in VaultExecution.lean")
    vault = code(VAULT.read_text())
    if "\ndef quantum (c : Config n) : Nat := 10 ^ (28 - c.scale.val)\n\nstructure Request" not in vault:
        raise ValueError("review underlying payment precision in Vault.lean")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Vault deposit, redemption request and claim match the Lean execution projection")
