"""Independent synthetic ledger for listing and local bridge settlement."""
import json
from pathlib import Path
import subprocess
import sys
from typing import NamedTuple
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_bridge_custody as proof
from lean_test_support import build_lean_modules


class Case(NamedTuple):
    route: int = 10
    actor: int = 1
    q: int = 3
    paused: int = 0
    prior: int = 0  # 1 outbound, 2 consumed, 3 listed
    proof: int = 2
    reject: int = 0  # 1 deny ledger, 2 closed mint, 3 disable registry
    home: int = 0
    decimals: int = 28


def examples():
    for route in range(10, 14):
        c = Case(route)
        for actor in range(3):
            for q in (0, 1, 3, 4, 9, 10, 14, 15, 25):
                yield c._replace(actor=actor, q=q)
            yield c._replace(actor=actor, reject=1)
        for paused in (7, 8):
            yield c._replace(paused=paused)
        for prior in (1, 2, 3):
            yield c._replace(prior=prior)
        for reject in (2, 3):
            yield c._replace(reject=reject)
        yield c._replace(proof=1)
    yield Case(14)  # missing route
    yield Case(15)  # disabled route
    for home, decimals in ((-1, 0), (0, -1), (1, 0), (9, 1), (7, 29)):
        yield Case(home=home, decimals=decimals)


def reference(c):
    # 10 and 11 share a key. Route 12 uses a different key with the
    # same coin and custody account. Its three locked units are separate.
    route, actor, q = c.route, c.actor, c.q
    balances = {7: [24, 14, 5], 8: [4, 10, 1], 9: [3, 9, 4]}

    def ledger(b):
        return [x for row in b.values() for x in [sum(row), *row]]

    def listing():
        if c.prior == 3 or c.reject == 3 or c.home < 0 or not 0 <= c.decimals <= 28:
            return []
        b = {i: row.copy() for i, row in balances.items()}
        if actor != 2 and q:
            if c.reject == 1 or b[9][actor] < q:
                return []
            b[9][actor] -= q
            b[9][2] += q
        return [7, actor, c.home, c.decimals, q, 8, 1, 6, 2, 1] + ledger(b)

    def settle(send):
        if route >= 14 or not q:
            return []
        coin = 8 if route == 13 else 7
        if c.paused == coin or (c.reject == 1 and (send or actor or coin != 7)):
            return []
        slot = 1 if route == 12 else 0
        locks = [9, 3, 0]
        nonce = [50, 51, 52, 53]
        b = {i: row.copy() for i, row in balances.items()}
        record = [10, 1, 77, 2, 15] if c.prior == 1 else []
        consumed = int(c.prior == 2)
        if send:
            if record or b[coin][actor] < q or (coin == 7 and actor == 0):
                return []
            b[coin][actor] -= q
            if coin == 7:
                locks[slot] += q
                b[coin][0] += q
            record = [route, actor, 98, q, nonce[route - 10]]
            nonce[route - 10] += 1
        else:
            if consumed or c.proof != 2:
                return []
            consumed = 1
            if coin == 7:
                if locks[slot] < q:
                    return []
                locks[slot] -= q
                b[coin][0] -= q
            elif c.reject == 2:
                return []
            b[coin][actor] += q
        return ledger(b) + locks + nonce + [consumed, 1] + record + [10, 1, 77, 2, 15]

    return [listing(), settle(True), settle(False)]


PROGRAM = """
import SoraSwap.BridgeCustody
open SoraSwap SoraSwap.BridgeCustody SoraSwap.BridgeCustody.Projection SoraSwap.Settlement

def original : Ledger.State 3 :=
  ⟨fun _ => .unlimited,
   fun x => if x == 7 then 43 else if x == 8 then 15 else if x == 9 then 16 else 0,
   fun x i => if x == 7 then (if i == 0 then 24 else if i == 1 then 14 else 5)
     else if x == 8 then (if i == 0 then 4 else if i == 1 then 10 else 1)
     else if x == 9 then (if i == 0 then 3 else if i == 1 then 9 else 4) else 0⟩

def ledger (l : Ledger.State 3) : List Nat :=
  [7,8,9].flatMap fun x => [l.supply x, l.balance x 0, l.balance x 1, l.balance x 2]

def listing : Option (Listing 3) → List Nat
  | none => []
  | some x => [x.asset, x.registrant.val, x.home.toNat, x.decimals.toNat, x.fee]

def outbound : Option (Outbound 3) → List Nat
  | none => []
  | some e => [e.route, e.sender.val, e.recipient, e.amount, e.nonce]

def evaluate (route : Nat) (a : Fin 3) (q paused prior : Nat) (caller : Fin 3)
    (reject : Nat) (home decimals : Int) : List (List Nat) :=
  let auth : Ledger.Admit 3 := fun _ _ => reject != 1
  let l := { original with policy := fun _ => if reject == 2 then .closed else .unlimited }
  let book : Book 3 := ⟨l, fun k => if k == 5 || (k == 4 && prior == 3) then some ⟨8,1,6,2,1⟩ else none⟩
  let registerKey := fun b => register auth b (reject != 3) 2 a 9 q 4 7 home decimals
  let result := match registerKey book with
    | none => []
    | some b => if (registerKey b).isSome then [999] else
        listing (b.entries 4) ++ listing (b.entries 5) ++ ledger b.ledger
  let reg : Registry 3 := ⟨fun r => if r == 12 then 5 else if r == 13 then 6 else 4,
    fun k => if k == 6 then 8 else 7, fun _ => 0, fun k => if k == 6 then 34 else 0⟩
  let p : Controls 3 := ⟨fun r => r != 14, fun r => r != 15, fun x => x == paused, 2⟩
  let s : State 3 := ⟨l, fun k => if k == 4 then 9 else if k == 5 then 3 else 0, fun r => 40+r,
    fun i => if i == 16 || (i == 17 && prior == 1) then some ⟨10,1,77,2,15⟩ else none,
    fun i => i == 16 || (i == 17 && prior == 2)⟩
  let run := fun direction =>
    let call : Call 3 := ⟨route,17,q,direction⟩
    match settle reg p auth s call with
    | none => []
    | some t => if (settle reg p auth t call).isSome then [999] else
        ledger t.ledger ++ [t.locked 4, t.locked 5, t.locked 6, t.nextNonce 10, t.nextNonce 11,
          t.nextNonce 12, t.nextNonce 13, (t.consumed 17).toNat, (t.consumed 16).toNat] ++
          outbound (t.outbound 17) ++ outbound (t.outbound 16)
  [result, run (.send a 98), run (.receive caller a)]

namespace SharedVault

def reg : Registry 3 := ⟨fun r => if r == 12 then 5 else 4,fun _ => 7,fun _ => 0,fun _ => 0⟩
def ctl : Controls 3 := ⟨fun _ => true,fun _ => true,fun _ => false,2⟩
def allow : Ledger.Admit 3 := fun _ _ => true
def deny : Ledger.Admit 3 := fun _ _ => false
def a : Call 3 := ⟨10,17,6,.send 1 90⟩
def b : Call 3 := ⟨12,18,4,.send 2 91⟩
def one := (settle reg ctl allow (initial original) a).getD (initial original)
def both := (settle reg ctl allow one b).getD one
def inbound (to : Fin 3) (q : Nat) : Call 3 := ⟨11,19,q,.receive 2 to⟩

theorem reached : Run reg (initial original) [a,b] both :=
  .cons (t := one) (p := ctl) (auth := allow) rfl
    (.cons (t := both) (p := ctl) (auth := allow) rfl (.nil _))

theorem group : Group reg 7 0 [4,5] := ⟨by decide,fun _ _ => ⟨rfl,rfl,rfl⟩⟩

theorem guarded : ∀ x ∈ [a,b], Protected reg 7 0 [4,5] x := by
  simp [Protected,a,b,reg]

-- Two locks share one asset and vault. A second route can release the
-- first lock, but it cannot draw on the other lock or the opening surplus.
example : both.ledger.balance 7 0 = 34 ∧ allocated [4,5] both = 10 := ⟨rfl,rfl⟩
example : ∃ z, settle reg ctl allow both (inbound 1 6) = some z :=
  (release_iff (e := inbound 1 6) (who := 2) (recipient := 1)
    reached group guarded (by decide) rfl).mpr ⟨rfl,fun _ => rfl⟩
example : settle reg ctl allow both (inbound 1 7) = none := rfl
example : settle reg ctl deny both (inbound 1 6) = none := rfl
example : ∃ z, settle reg ctl deny both (inbound 0 6) = some z :=
  (release_iff (e := inbound 0 6) (who := 2) (recipient := 0)
    reached group guarded (by decide) rfl).mpr ⟨rfl,fun h => False.elim (h rfl)⟩

end SharedVault
"""


class BridgeCustody(unittest.TestCase):
    def test_ledger_sources_and_replay(self):
        build_lean_modules("SoraSwap.BridgeCustody")
        cases = list(examples())
        program = PROGRAM + "#eval [\n" + ",\n".join(
            "evaluate " + " ".join(f"({v})" for v in case) for case in cases) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        for case, observed in zip(cases, json.loads(run.stdout), strict=True):
            with self.subTest(case=case):
                self.assertEqual(observed, reference(case))

    def test_contract_mutations(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        proof.check(source, model)
        changes = [
            ("zero_quantity", "zero = 0", "zero = 1"),
            ("sora_domain", "return 0", "return 1"),
            ("assert_proof_authority", "BridgeProofAuthority ==", "BridgeGuardian =="),
            ("assert_route_exists", "RouteAssetKey.contains", "RouteEnabled.contains"),
            ("assert_route_asset_not_paused", "== 0", "!= 0"),
            ("asset_guardian_paused", "unwrap_or(0)", "unwrap_or(1)"),
            ("asset_locked_value", "AssetLockedTotal", "AssetListingPaid"),
            ("route_vault_value", "RouteVaultAccount", "RouteOwner"),
            ("move_asset_if_needed", "amount > zero_quantity()", "amount >= zero_quantity()"),
            ("move_asset_if_needed", "source != destination", "source == destination"),
            ("move_asset_if_needed", "source: source", "source: destination"),
            ("move_asset_if_needed", "amount: amount", "amount: ListingFeeAmount"),
            ("charge_listing_fee", "registrant != TreasuryAccount", "registrant == TreasuryAccount"),
            ("charge_listing_fee", "destination: TreasuryAccount", "destination: BridgeOwner"),
            ("charge_listing_fee", "amount: ListingFeeAmount", "amount: zero_quantity()"),
            ("register_bridge_asset", "RegistryEnabled == 1", "RegistryEnabled == 0"),
            ("register_bridge_asset", "!RegisteredAsset.contains", "RegisteredAsset.contains"),
            ("register_bridge_asset", "home_domain >= 0", "home_domain > 0"),
            ("register_bridge_asset", "decimals <= 28", "decimals < 28"),
            ("register_bridge_asset", "charge_listing_fee(registrant);", ""),
            ("register_bridge_asset", "AssetListingPaid[asset_key] = ListingFeeAmount",
             "AssetListingPaid[asset_key] = zero_quantity()"),
            ("store_route", "NextOutboundNonce[route] = 1", "NextOutboundNonce[route] = 0"),
            ("spend_outbound", "== sora_domain()", "!= sora_domain()"),
            ("spend_outbound", "source: sender", "source: vault"),
            ("spend_outbound", "asset_locked_value(asset_key) +", "asset_locked_value(asset_key) -"),
            ("spend_outbound", "burn(account: sender", "burn(account: vault"),
            ("spend_outbound", "(coin == local_asset ? amount : 0)", "(coin == local_asset ? 0 : amount)"),
            ("settle_inbound", "amount <= locked", "amount < locked"),
            ("settle_inbound", "locked - amount", "locked + amount"),
            ("settle_inbound", "recipient != vault", "recipient == vault"),
            ("settle_inbound", "destination: recipient", "destination: vault"),
            ("settle_inbound", "mint(account: recipient", "mint(account: vault"),
            ("settle_inbound", "asset_definition: local_asset)) + amount", "asset_definition: local_asset)) - amount"),
            ("lock_to_remote", "!OutboundRoute.contains", "OutboundRoute.contains"),
            ("lock_to_remote", "== 0 ? amount : 0", "!= 0 ? amount : 0"),
            ("lock_to_remote", "who == context::authority()", "who == BridgeOwner"),
            ("lock_to_remote", "unwrap_or(0) != 0 &&", "unwrap_or(0) == 0 &&"),
            ("lock_to_remote", "let sender = context::authority()", "let sender = BridgeOwner"),
            ("lock_to_remote", "OutboundRecipient[transfer] = recipient", "OutboundRecipient[transfer] = route"),
            ("lock_to_remote", "next_nonce + 1", "next_nonce - 1"),
            ("finalize_inbound", "assert_proof_authority();", ""),
            ("finalize_inbound", "ConsumedInbound.get(message_id).unwrap_or(0) == 0", "true"),
            ("finalize_inbound", "|| recipient != RouteVaultAccount", "|| recipient == RouteVaultAccount"),
            ("finalize_inbound", "old(ledger::asset::total_supply(asset_definition: coin)) +",
             "old(ledger::asset::total_supply(asset_definition: coin)) -"),
            ("finalize_inbound", "ConsumedInbound[message_id] = 1", "ConsumedInbound[message_id] = 0"),
            ("resume_route", "RouteEnabled[route] = 1;", "RouteEnabled[route] = 1; ConsumedInbound[route] = 0;"),
            ("resume_route", "RouteEnabled[route] = 1;", "RouteEnabled[route] = 1; charge_listing_fee(BridgeOwner);"),
        ]
        for name in ("lock_to_remote", "finalize_inbound"):
            changes.extend([(name, "assert_route_asset_not_paused(route);", ""),
                            (name, "RouteEnabled.get(route)", "RouteGoverned.get(route)"),
                            (name, "amount > zero_quantity()", "amount >= zero_quantity()")])
        for name in ("register_bridge_asset", "lock_to_remote", "finalize_inbound"):
            changes.append((name, "authorize(AssetOps)", "authorize(anyone)"))
        for name, old, new in changes:
            with self.subTest(function=name, fragment=old):
                start, marker, tail = source.partition("fn " + name + "(")
                self.assertIn(old, tail.partition("fn ")[0])
                with self.assertRaises(ValueError):
                    proof.check(start + marker + tail.replace(old, new, 1), model)

    def test_model_mutations(self):
        source, model = proof.CONTRACT.read_text(), proof.MODEL.read_text()
        settlement = proof.SETTLEMENT.read_text()
        projected = proof.project(source.replace("locked - amount", "locked + amount"))[1]
        self.assertIn("else s.locked key + e.amount", projected)
        for old, new in (
            ("enabled ∧", "true ∧"),
            ("(s.entries key).isNone", "(s.entries key).isSome"),
            ("decimals ≤ 28", "decimals ≤ 29"),
            ("caller ≠ treasury", "caller = treasury"),
            ("transfer caller treasury fee", "transfer treasury caller fee"),
            ("home, decimals, fee", "home, decimals, 0"),
        ):
            with self.subTest(listing=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1), settlement)
        for old, new in (
            (".send .. => true", ".send .. => false"),
            ("p.enabled e.route", "true"),
            ("!p.paused (c.asset k)", "true"),
            ("0 < e.amount", "0 ≤ e.amount"),
            ("sender != c.vault k", "sender == c.vault k"),
            ("caller == p.proofAuthority", "true"),
            ("!s.consumed e.id", "true"),
            ("e.amount ≤ s.locked k", "e.amount < s.locked k"),
            ("transfer sender vault", "transfer vault sender"),
            ("burn sender", "burn vault"),
            ("recipient = vault", "recipient ≠ vault"),
            ("mint recipient", "mint vault"),
            ("Ledger.step auth l op", "some l"),
            ("s.locked key - e.amount", "s.locked key + e.amount"),
            ("s.nextNonce r + 1", "s.nextNonce r"),
            ("then some entry", "then none"),
            ("then true else s.consumed", "then false else s.consumed"),
            ("if permitted c p s e", "if true"),
        ):
            with self.subTest(settlement=old):
                self.assertIn(old, settlement)
                with self.assertRaises(ValueError):
                    proof.check(source, model, settlement.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
