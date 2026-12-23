"""Project the referral registry's bindings, funding, rounding and claims.

The model starts with decoded, nonnegative quantities and successful
authority checks. Reject new mutable paths, changed ledger operands or
unreviewed control flow, including edits to helpers.
"""
from __future__ import annotations

import re

from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = ROOT / "contracts/referral/registry.ko"
MODEL = ROOT / "formal/SoraSwap/ReferralExecution.lean"


def project(source: str):
    words = tokens(source)
    table = declarations(words)
    if words[:3] != ["seiyaku", "ReferralRegistry", "{"]:
        raise ValueError("unexpected referral contract")
    storage = """state AssetDefinitionId RewardAsset; state AccountId Treasury;
        state quantity ClaimThreshold; state int DirectShareBps; state int ParentShareBps;
        state StateMap<Name, AccountId> MemberOwner; state StateMap<Name, Name> ParentMember;
        state StateMap<Name, quantity> Accrued; state StateMap<Name, quantity> TotalAccrued;
        state StateMap<Name, quantity> TotalClaimed; state StateMap<Name, int> ClaimCount;"""
    if (words.count("state") != 11 or words[words.index("state"):words.index("fn")] != tokens(storage)):
        raise ValueError("unexpected referral storage")
    checked, values = set(), {}
    ops = {"+": "+", "-": "-", ">=": "≥", ">": ">", "!=": "≠", "==": "=", "<=": "≤"}

    def match(signature, body, role="initializer"):
        name = signature.partition("(")[0]
        kind = "hajimari" if name == "hajimari" else "private" if role == "initializer" else "kotoage"
        if table.get(name, ())[:2] != (kind, role):
            raise ValueError(f"unexpected authority for {name}")
        checked.add(name)
        pos = words.index(name) if kind == "hajimari" else next(
            i for i, word in enumerate(words) if word == name and words[i-1] == "fn")
        header = tokens(signature)
        if words[pos:pos+len(header)] != header:
            raise ValueError(f"changed signature for {name}")
        pattern = re.sub(r"@(\w+)", r"\1.get(key: member).unwrap_or(default: 0)", body)
        expected = tokens(pattern.replace("E::", "ReferralError::"))
        for key, actual in zip(expected, table[name][2], strict=True):
            if key.startswith("op_"):
                if actual not in ops or values.setdefault(key, ops[actual]) != ops[actual]:
                    raise ValueError(f"inconsistent operator in {name}")
            elif key == "bpsDenominator":
                if not re.fullmatch("[1-9](?:_?[0-9])*", actual):
                    raise ValueError(f"invalid basis in {name}")
                number = int(actual.replace("_", ""))
                if values.setdefault(key, number) != number:
                    raise ValueError(f"inconsistent basis in {name}")
            elif actual != key:
                raise ValueError(f"unexpected token {actual} in {name}, expected {key}")

    match("validate_share_bps(int direct_share_bps, int parent_share_bps)", """
        require(direct_share_bps >= 0 && direct_share_bps op_max bpsDenominator, E::InvalidDirectShare,);
        require(parent_share_bps >= 0 && parent_share_bps op_max bpsDenominator, E::InvalidParentShare,);
        require(direct_share_bps + parent_share_bps op_sum bpsDenominator, E::InvalidShareSum);""")
    match("assert_member_bound(Name member)",
          "require(MemberOwner.contains(key: member), E::MemberMissing);")
    match("init_member_accounting(Name member)", """
        Accrued[member] = 0; TotalAccrued[member] = 0; TotalClaimed[member] = 0; ClaimCount[member] = 0;""")
    match("accrue_member(Name member, quantity amount)", """
        if amount op_positive 0 {
            Accrued[member] = @Accrued op_earn amount;
            TotalAccrued[member] = @TotalAccrued op_earn amount;
        }""")
    match("direct_reward(quantity _ amount, int _ bps, int _ scale) -> quantity", """
        return amount.mul_div_round(multiplier: decimal::from_int(value: bps), divisor: bpsDenominator,
          scale: scale, mode: Rounding::floor,);""")
    match("move_asset_if_needed(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,)", """
        if amount op_positive 0 {
          require(source op_apart destination, E::SelfTransfer);
          ledger::asset::transfer(source:source, destination:destination, asset_definition:asset, amount:amount,);
        }""")
    match("hajimari(AssetDefinitionId reward_asset, AccountId treasury, quantity claim_threshold, "
          "int direct_share_bps, int parent_share_bps,)", """
        require(claim_threshold op_positive 0, E::InvalidClaimThreshold);
        validate_share_bps(direct_share_bps: direct_share_bps, parent_share_bps: parent_share_bps);
        RewardAsset = reward_asset; Treasury = treasury; ClaimThreshold = claim_threshold;
        DirectShareBps = direct_share_bps; ParentShareBps = parent_share_bps;""")
    bind = """require(!MemberOwner.contains(key: member), E::MemberAlreadyExists);
              MemberOwner[member] = context::authority();"""
    init = "init_member_accounting(member: member);"
    match("bind_member(Name member)", bind + init, "entry")
    match("bind_member_with_parent(Name member, Name parent_member)", """
        require(member op_apart parent_member, E::InvalidParentMember);
        assert_member_bound(member: parent_member);""" + bind + "ParentMember[member] = parent_member;" + init, "entry")
    match("accrue(Name member, quantity amount)", """
        assert_member_bound(member: member);
        require(amount op_positive 0, E::InvalidAccrualAmount);
        let definition = ledger::query::asset_definition(RewardAsset).expect(E::RewardAssetMissing);
        let scale = definition.numeric_scale.unwrap_or(28);
        require(amount.div_round(divisor: 1, scale: scale, mode: Rounding::floor) == amount, E::InvalidRewardPrecision);
        move_asset_if_needed(source:context::authority(), destination:Treasury, asset:RewardAsset, amount:amount,);
        if let Option::some(parent_member) = ParentMember.get(key: member) {
            let direct_share = direct_reward(amount, DirectShareBps, scale);
            let parent_share = amount op_residual direct_share;
            prove(direct_share + parent_share == amount);
            accrue_member(member: member, amount: direct_share);
            accrue_member(member: parent_member, amount: parent_share);
        } else { accrue_member(member: member, amount: amount); }""", "assetOps")
    match("claim(Name member)", """
        assert_member_bound(member: member);
        let claimant = context::authority();
        let owner = MemberOwner.get(key: member).unwrap_or(default: claimant);
        require(claimant op_owner owner, E::ClaimantMismatch);
        let amount = @Accrued;
        require(amount op_positive 0, E::NothingAccrued);
        require(amount op_threshold ClaimThreshold, E::BelowClaimThreshold);
        move_asset_if_needed(source:Treasury, destination:claimant, asset:RewardAsset, amount:amount,);
        Accrued[member] = 0;
        TotalClaimed[member] = @TotalClaimed op_paid amount;
        ClaimCount[member] = @ClaimCount op_count 1;""", "assetOps")
    if checked != {name for name, (kind, _, _) in table.items() if kind != "view"}:
        raise ValueError("unreviewed referral entry or helper")
    if values["op_positive"] != ">" or values["op_threshold"] != "≥":
        raise ValueError("unexpected referral positivity or threshold test")
    return values


def check(source: str, model: str):
    values = project(source)
    for name, template in DEFINITIONS.items():
        expected = re.sub(r"@(\w+)", lambda m: str(values[m[1]]), template).strip()
        actual = re.findall(rf"^def {name}\b.*?(?=\n\n)", model, re.MULTILINE | re.DOTALL)
        if actual != [expected]:
            raise ValueError(f"review the referral model's {name}")


DEFINITIONS = {
    "valid": """
def valid (c : Config n) :=
  0 < c.threshold ∧ c.direct @op_max @bpsDenominator ∧ c.parent @op_max @bpsDenominator ∧ c.direct + c.parent @op_sum @bpsDenominator ∧ 0 < c.tick
""",
    "blank": """
def blank : Member n m := ⟨none, none, 0, 0, 0, 0⟩
""",
    "initial": """
def initial (l : Ledger.State n) (m : Nat) : Registry n m := ⟨l, fun _ => blank⟩
""",
    "put": """
def put (b : Book n m) (i : Fin m) (x : Member n m) : Book n m :=
  fun j => if j = i then x else b j
""",
    "creditTo": """
def creditTo (b : Book n m) (i : Fin m) (q : Nat) : Book n m :=
  if 0 < q then put b i { b i with pending := (b i).pending @op_earn q, earned := (b i).earned @op_earn q }
  else b
""",
    "split": """
def split (c : Config n) (amount : Nat) := Pricing.down (amount * c.direct) @bpsDenominator c.tick
""",
    "allocate": """
def allocate (c : Config n) (b : Book n m) (i : Fin m) (q : Nat) : Book n m :=
  match (b i).parent with
  | none => creditTo b i q
  | some p => creditTo (creditTo b i (split c q)) p (q @op_residual split c q)
""",
    "cleared": """
def cleared (x : Member n m) :=
  { x with pending := 0, paid := x.paid @op_paid x.pending, count := x.count @op_count 1 }
""",
    "parentOK": """
def parentOK (b : Book n m) (i : Fin m) : Option (Fin m) → Bool
  | none => true
  | some p => decide (i @op_apart p) && (b p).owner.isSome
""",
    "execute": """
def execute (c : Config n) (auth : Admit n) (s : Registry n m) (i : Fin m) (actor : Fin n) :
    Call m → Option (Registry n m)
  | .bind p =>
    if (s.book i).owner = none ∧ parentOK s.book i p then
      some ⟨s.ledger, put s.book i { (blank : Member n m) with owner := some actor, parent := p }⟩
    else none
  | .accrue q found =>
    if (s.book i).owner.isSome ∧ 0 < q ∧ found ∧ c.tick ∣ q ∧ actor @op_apart c.treasury then
      (step auth s.ledger ⟨c.asset, .transfer actor c.treasury q⟩).map
        fun l => ⟨l, allocate c s.book i q⟩
    else none
  | .claim =>
    let x := s.book i
    if x.owner @op_owner some actor ∧ 0 < x.pending ∧ c.threshold ≤ x.pending ∧ c.treasury @op_apart actor then
      (step auth s.ledger ⟨c.asset, .transfer c.treasury actor x.pending⟩).map
        fun l => ⟨l, put s.book i (cleared x)⟩
    else none
""",
    "applyCall": """
def applyCall (c : Config n) (auth : Admit n) (s : Registry n m) (i : Fin m) (actor : Fin n)
    (call : Call m) := (execute c auth s i actor call).getD s
""",
    "due": """
def due (b : Book n m) := ((List.finRange m).map fun i => (b i).pending).sum
""",
}


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("Referral binding, precision, funded shares and claims match the Lean projection")
