"""Check projected farm assignments and the reviewed reward and transfer paths."""
from __future__ import annotations

import re

from check_asset_access import declarations
from contract_projection import reviewed_tokens
from verify_contract_proofs import ROOT, permission_tokens as tokens

FARM = ROOT / "contracts/farms/farm.ko"
MODEL = ROOT / "formal/SoraSwap/FarmLedger.lean"
CALLS = MODEL.with_name("FarmCalls.lean")
JOURNAL = MODEL.with_name("FarmJournal.lean")

STATES = """state AssetDefinitionId StakeAsset;
state AssetDefinitionId RewardAsset;
state AccountId Treasury;
state quantity RewardRate;
state quantity TotalStaked;
state quantity RewardBudget;
state quantity RewardDistributed;
state int CurrentSlot;
state int LastAccrualSlot;
state int GlobalRewardIndex;
state decimal RewardIndexRemainder;
state quantity RewardIndexBasis;
state StateMap<Name, AccountId> PositionOwner;
state StateMap<Name, quantity> StakeOf;
state StateMap<Name, quantity> Accrued;
state StateMap<Name, int> RewardDebt;
state StateMap<Name, decimal> CarryDebt;
state StateMap<Name, quantity> PositionClaimed;"""

# reviewed_tokens separately pins the proof clauses. Extra entry guards
# change the successful calls and remain in the executable header.
PUBLIC = {
    "sync_slot": "() authorize(Entry) -> quantity",
    "fund_rewards": "(quantity amount) authorize(AssetOps) -> quantity",
    "stake": "(Name position, quantity amount) authorize(AssetOps)",
    "unstake": "(Name position, quantity amount) authorize(AssetOps)",
    "claim": "(Name position) authorize(AssetOps)",
}

# The same routes specify both the complete contract calls and the Lean operations.
ROUTES = {
    "fund": ("fund_rewards", "context::authority()", "Treasury", "RewardAsset", "amount"),
    "stake": ("stake", "staker", "Treasury", "StakeAsset", "amount"),
    "unstake": ("unstake", "Treasury", "staker", "StakeAsset", "amount"),
    "claim": ("claim", "Treasury", "staker", "RewardAsset", "reward"),
}


def extract(source: str) -> str:
    words = reviewed_tokens(source)

    def unique(scope, text):
        part = tokens(text)
        hits = [i for i, t in enumerate(scope) if t == part[0] and scope[i:i+len(part)] == part]
        if len(hits) != 1:
            raise ValueError(f"missing or repeated farm fragment {text.strip().splitlines()[0]}")
        return hits[0]

    header = tokens("seiyaku Farm { permission AssetOps; permission Entry;")
    if words[:len(header)] != header:
        raise ValueError("unreviewed farm contract or permissions")
    if words.count("state") != STATES.count("state ") or words.count("permission") != 2:
        raise ValueError("unreviewed farm fields or permissions")
    unique(words, STATES)
    table = declarations(words)
    helpers = {
        "reward_index_scale": "() -> int",
        "checked_quantity": "(decimal value) -> quantity",
        "assert_position_owner": "(Name position, AccountId staker)",
        "move_asset_if_needed": "(AccountId source, AccountId destination, AssetDefinitionId asset, quantity amount,)",
        "position_reward": "(quantity _ stake_amount, int _ index_delta) -> quantity",
        "claimable_reward": "(quantity _ accrued, int _ scale) -> quantity",
        "carry_share": "(quantity _ amount) -> decimal",
        "accrue_position": "(Name position)",
        "sync_slot_impl": "(int next_slot) -> quantity",
    }
    if ({name for name, (kind, _, _) in table.items() if kind == "kotoage"} != PUBLIC.keys()
            or {name for name, (kind, _, _) in table.items() if kind == "private"} != helpers.keys()
            or "kaizen" in table or "requires" in words):
        raise ValueError("unreviewed farm entry, helper or guard")
    for name, signature in helpers.items():
        unique(words, f"fn {name}{signature}")
    for name, header in PUBLIC.items():
        unique(words, f"kotoage fn {name}{header} {{")
    mutators = {"ledger", "sync_slot_impl", "accrue_position", "move_asset_if_needed"} | PUBLIC.keys()
    for name, (kind, _, code) in table.items():
        if kind == "view":
            # mirror_position assigns a local flag. No view updates a slot or calls a mutator.
            if (mutators.intersection(code) or "[" in code or
                    any(w == "=" and code[j-1] != "position_registered" for j, w in enumerate(code))):
                raise ValueError(f"unreviewed farm view path in {name}")

    def body(name):
        return ["{", *table[name][2], "}"]

    def reviewed(name, expected):
        if body(name) != tokens(expected):
            raise ValueError(f"unreviewed farm implementation of {name}")

    # Review new read/write forms, additional checkpoints and indirect uses.
    counts = {"TotalStaked": 14, "RewardBudget": 10, "StakeOf": 8,
              "RewardDistributed": 5, "PositionClaimed": 5, "Accrued": 9,
              "PositionOwner": 7, "CarryDebt": 7, "RewardIndexRemainder": 7,
              "RewardIndexBasis": 5, "GlobalRewardIndex": 9, "RewardDebt": 6,
              "sync_slot_impl": 6, "accrue_position": 4, "move_asset_if_needed": 5,
              "Treasury": 7, "StakeAsset": 5, "RewardAsset": 6, "RewardRate": 6,
              "CurrentSlot": 7, "hajimari": 1}
    for name, count in counts.items():
        if words.count(name) != count:
            raise ValueError(f"unreviewed farm use of {name}")
    # Pin the branches, guards and conversions independently of the arithmetic
    # assignments extracted below for FarmLedger.Updates and FarmArithmetic.
    unique(words, """hajimari(AssetDefinitionId stake_asset, AssetDefinitionId reward_asset,
            AccountId treasury, quantity reward_rate,) {
        StakeAsset = stake_asset;
        RewardAsset = reward_asset;
        Treasury = treasury;
        RewardRate = reward_rate;
        TotalStaked = 0;
        RewardBudget = 0;
        RewardDistributed = 0;
        CurrentSlot = context::block_height();
        LastAccrualSlot = context::block_height();
        GlobalRewardIndex = 0;
        RewardIndexRemainder = 0;
        RewardIndexBasis = 0;
    }""")
    unique(words, "fn reward_index_scale() -> int { return 1_000_000_000; }")
    reviewed("checked_quantity", """{
        return match quantity::try_from_decimal(value: value) {
            Result::ok(amount) => amount,
            Result::err(_) => { require(false, FarmError::InvalidQuantityConversion); 0 },
        };
    }""")
    reviewed("position_reward", """{
        return stake_amount.mul_div_round(
            multiplier: decimal::from_int(value: index_delta),
            divisor: decimal::from_int(value: reward_index_scale()),
            scale: 28, mode: Rounding::floor,);
    }""")
    reviewed("carry_share", """{
        if amount == 0 || RewardIndexRemainder == 0 { return 0; }
        return RewardIndexRemainder.mul_div_round(
            multiplier: decimal::from_quantity(value: amount),
            divisor: decimal::from_quantity(value: RewardIndexBasis),
            scale: 28, mode: Rounding::floor,);
    }""")
    reviewed("accrue_position", """{
        let stake_amount = StakeOf.get(key: position).unwrap_or(default: 0);
        let delta = GlobalRewardIndex - RewardDebt.get(key: position).unwrap_or(default: 0);
        let debt = CarryDebt.get(position).unwrap_or(0);
        if stake_amount > 0 && (RewardIndexRemainder > 0 || debt > 0) {
            let share = carry_share(stake_amount);
            let indexed = decimal::from_quantity(value: stake_amount) * decimal::from_int(value: delta);
            let earned = indexed + share - debt;
            if earned > 0 {
                let pending = checked_quantity(value: earned.div_round(
                    divisor: decimal::from_int(value: reward_index_scale()), scale: 28, mode: Rounding::floor,));
                Accrued[position] = Accrued.get(key: position).unwrap_or(default: 0) + pending;
            }
            if stake_amount == TotalStaked {
                RewardIndexRemainder = 0;
                RewardIndexBasis = 0;
                CarryDebt[position] = 0;
            } else {
                CarryDebt[position] = share;
            }
        } else if stake_amount > 0 && delta > 0 {
            let pending = position_reward(stake_amount, delta);
            Accrued[position] = Accrued.get(key: position).unwrap_or(default: 0) + pending;
        }
        RewardDebt[position] = GlobalRewardIndex;
    }""")
    reviewed("sync_slot_impl", """{
        var quantity emitted = 0;
        require(next_slot >= CurrentSlot, FarmError::SlotRewind);
        if next_slot == CurrentSlot {
            LastAccrualSlot = next_slot;
            return 0;
        }
        if TotalStaked > 0 && RewardRate > 0 && RewardBudget > 0 {
            let elapsed = next_slot - CurrentSlot;
            emitted = checked_quantity(value: decimal::from_quantity(value: RewardRate)
                                        * decimal::from_int(value: elapsed),);
            if emitted > RewardBudget { emitted = RewardBudget; }
            if emitted > 0 {
                let scaled_emission = decimal::from_quantity(value: emitted)
                    * decimal::from_int(value: reward_index_scale()) + carry_share(TotalStaked);
                let rounded_index_delta = scaled_emission.div_round(
                    divisor: decimal::from_quantity(value: TotalStaked),
                    scale: 0, mode: Rounding::toward_zero,);
                let index_delta = decimal::to_int_exact(value: rounded_index_delta);
                RewardIndexRemainder = scaled_emission
                    - (decimal::from_int(value: index_delta) * decimal::from_quantity(value: TotalStaked,));
                RewardIndexBasis = TotalStaked;
                GlobalRewardIndex = GlobalRewardIndex + index_delta;
                RewardBudget = RewardBudget - emitted;
            }
        }
        CurrentSlot = next_slot;
        LastAccrualSlot = next_slot;
        return emitted;
    }""")
    reviewed("sync_slot", "{ return sync_slot_impl(next_slot: context::block_height()); }")
    unique(words, "fn claimable_reward(quantity _ accrued, int _ scale) -> quantity {"
                  "return accrued.div_round(divisor: 1, scale: scale, mode: Rounding::floor); }")
    reviewed("assert_position_owner", """{
        require(PositionOwner.contains(key: position), FarmError::PositionMissing);
        let owner = PositionOwner.get(key: position).unwrap_or(default: staker);
        require(owner == staker, FarmError::StakerMismatch);
    }""")
    reviewed("move_asset_if_needed", """{
        if amount > 0 {
            require(source != destination, FarmError::SelfTransfer);
            ledger::asset::transfer(source: source, destination: destination,
                                    asset_definition: asset, amount: amount,);
        }
    }""")

    out = ["namespace Updates", ""]

    def equation(scope, dest, name, lhs, x, rhs, y):
        first = unique(scope, dest + " =") + len(tokens(dest + " ="))
        expr = scope[first:scope.index(";", first)]
        left, right = tokens(lhs), tokens(rhs)
        if (len(expr) != len(left) + len(right) + 1 or expr[:len(left)] != left
                or expr[-len(right):] != right or expr[len(left)] not in ("+", "-")):
            raise ValueError(f"unreviewed operands in {name}")
        out.append(f"def {name} ({x} {y} : Nat) := {x} {expr[len(left)]} {y}")
        return f"{dest} = {lhs} {expr[len(left)]} {rhs};"

    def sequence(method, *parts):
        # Exact coverage catches additional guards, writes and transfers even
        # if they preserve the original ordering and state-reference counts.
        reviewed(ROUTES[method][0], "{ " + " ".join(parts) + " }")

    stake, unstake, claim, fund = map(body, ("stake", "unstake", "claim", "fund_rewards"))
    caller = "let staker = context::authority();"
    check = "assert_position_owner(position: position, staker: staker);"
    sync = "sync_slot_impl(next_slot: context::block_height());"
    checkpoint = "accrue_position(position: position);"

    def transfer(method):
        _, src, dst, asset, amount = ROUTES[method]
        return (f"move_asset_if_needed(source: {src}, destination: {dst}, "
                f"asset: {asset}, amount: {amount},);")

    owned = "StakeOf.get(key: position).unwrap_or(default: 0)"
    add_stake = equation(stake, "let next_stake", "addOwned", owned, "owned", "amount", "amount")
    add_total = equation(stake, "TotalStaked", "addTotal", "TotalStaked", "staked", "amount", "amount")
    take_stake = equation(unstake, "StakeOf[position]", "takeOwned", "staked", "owned", "amount", "amount")
    take_total = equation(unstake, "TotalStaked", "takeTotal", "TotalStaked", "staked", "amount", "amount")
    equation(body("sync_slot_impl"), "RewardBudget", "spend", "RewardBudget", "budget", "emitted", "emitted")
    top_up = equation(fund, "RewardBudget", "fund", "RewardBudget", "budget", "amount", "amount")
    remaining = equation(claim, "Accrued[position]", "remaining", "accrued", "accrued", "reward", "reward")
    distribute = equation(claim, "RewardDistributed", "distribute", "RewardDistributed", "distributed",
                          "reward", "reward")
    collect = equation(claim, "PositionClaimed[position]", "collect",
                       "PositionClaimed.get(key: position).unwrap_or(default: 0)", "claimed", "reward", "reward")

    positive = "require(amount > 0, FarmError::InvalidStakeAmount);"
    sequence("stake", caller, positive, sync, """if PositionOwner.contains(key: position) {
        assert_position_owner(position: position, staker: staker);
    } else {
        PositionOwner[position] = staker;
        Accrued[position] = 0;
        PositionClaimed[position] = 0;
        RewardDebt[position] = GlobalRewardIndex;
        StakeOf[position] = 0;
    }""", checkpoint, transfer("stake"), add_stake, "StakeOf[position] = next_stake;",
             add_total, "CarryDebt[position] = carry_share(next_stake);")
    sequence("unstake", caller, check, positive, sync, f"let staked = {owned};",
             "require(staked >= amount, FarmError::InsufficientStake);", checkpoint,
             transfer("unstake"), take_stake, take_total, "CarryDebt[position] = carry_share(staked - amount);")
    sequence("fund", "require(amount > 0, FarmError::InvalidRewardAmount);", sync,
             transfer("fund"), top_up, "return amount;")
    sequence("claim", caller, check, sync, checkpoint, """let accrued = Accrued.get(key: position).unwrap_or(default: 0);
        let definition = ledger::query::asset_definition(RewardAsset).expect(FarmError::RewardAssetMissing);
        let reward = claimable_reward(accrued, definition.numeric_scale.unwrap_or(28));
        require(reward > 0, FarmError::NoReward);""",
             transfer("claim"), remaining, distribute, collect, "RewardDebt[position] = GlobalRewardIndex;")
    # Project arithmetic from the guarded source bodies. Collapse only
    # known field reads, conversions and local variables into Lean operands.
    # Keep operator order and parentheses, including the signed debt terms.
    def arithmetic(method, dest, name, args, kind, operands):
        scope = body(method)
        start = unique(scope, dest + " =") + len(tokens(dest + " ="))
        expr = scope[start:scope.index(";", start)]
        atoms = [(tokens(fragment), var) for fragment, var in operands]
        parts = []
        while expr:
            for atom, var in atoms:
                if expr[:len(atom)] == atom:
                    parts.append(var)
                    expr = expr[len(atom):]
                    break
            else:
                if expr[0] not in {"+", "-", "*", "(", ")"}:
                    raise ValueError(f"unreviewed farm operand in {name}")
                parts.append(expr.pop(0))
        result = " ".join(parts).replace("( ", "(").replace(" )", ")")
        out.append(f"def {name} ({args} : {kind}) := {result}")

    unit = table["reward_index_scale"][2][1].replace("_", "")
    out.append(f"def rewardScale : Nat := {int(unit)}")
    arithmetic("accrue_position", "let delta", "debtDelta", "index debt", "Int", [
        ("GlobalRewardIndex", "index"),
        ("RewardDebt.get(key: position).unwrap_or(default: 0)", "debt")])
    arithmetic("accrue_position", "let earned", "netCredit", "indexed share debt", "Int",
               [(v, v) for v in ("indexed", "share", "debt")])
    arithmetic("sync_slot_impl", "let elapsed", "period", "height slot", "Nat",
               [("next_slot", "height"), ("CurrentSlot", "slot")])
    arithmetic("sync_slot_impl", "let scaled_emission", "scaledAmount", "amount carry", "Nat", [
        ("decimal::from_quantity(value: emitted)", "amount"),
        ("decimal::from_int(value: reward_index_scale())", "rewardScale"),
        ("carry_share(TotalStaked)", "carry")])
    arithmetic("sync_slot_impl", "RewardIndexRemainder", "leftover", "scaled delta total", "Nat", [
        ("scaled_emission", "scaled"),
        ("decimal::from_int(value: index_delta)", "delta"),
        ("decimal::from_quantity(value: TotalStaked,)", "total")])
    arithmetic("sync_slot_impl", "GlobalRewardIndex", "addIndex", "index delta", "Nat",
               [("GlobalRewardIndex", "index"), ("index_delta", "delta")])
    return "\n".join([*out, "", "end Updates"])


def journal_projection() -> str:
    names = ["def Method.name : Method → String"]
    operations = ["def operation (v : Venue n) (y : Payment n) : Ledger.Op n :=", "  match y.method with"]
    accounts = {"context::authority()": "y.caller", "staker": "y.caller", "Treasury": "v.treasury"}
    assets = {"StakeAsset": "v.principal", "RewardAsset": "v.reward"}
    for method, (entry, src, dst, asset, _) in ROUTES.items():
        names.append(f'  | .{method} => "farms.farm.{entry}"')
        operations.append(f"  | .{method} => ⟨{assets[asset]},.transfer {accounts[src]} {accounts[dst]} y.amount⟩")
    return "\n".join(names) + "\n\n" + "\n".join(operations) + """

def call (labels : Labels) (v : Venue n) (y : Payment n) : Invocation n :=
  ⟨labels y.method,y.auth,[operation v y]⟩

def row (labels : Labels) (v : Venue n) (y : Payment n) :=
  (labels y.method, operation v y)"""


def code(text: str) -> str:
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
    if "/-" in lean or "-/" in lean:
        raise ValueError("unreviewed comments in farm projection")
    return "\n".join(line.rstrip() for line in lean.splitlines() if line.strip())


def check_definitions(name: str, model: str, expected: str):
    """Match complete reviewed top-level definitions, including their indented branches."""
    lean = code(model)
    for block in expected.split("\n\n"):
        head = block.split()[1]
        matches = re.findall(rf"^def {re.escape(head)} [^\n]*(?:\n[ \t]+[^\n]*)*", lean, flags=re.M)
        if matches != [block]:
            raise ValueError(f"review {name}.{head} against the public farm calls")


def check(source: str, model: str, calls: str | None = None, journal: str | None = None):
    ledger = code(model)
    if ledger.count("namespace Updates") != 1 or code(extract(source)) not in ledger:
        raise ValueError("farm updates changed, review the Lean projection")
    check_definitions("FarmCalls", CALLS.read_text() if calls is None else calls, CALL_PROJECTION)
    check_definitions("FarmJournal", JOURNAL.read_text() if journal is None else journal, journal_projection())


# The contract and the executable whole-call model stage writes differently.
# Keep the reviewed state transitions explicit, including name lookup, old-budget
# synchronization, pre-resize accrual, transfer arguments and refusal handling.
CALL_PROJECTION = """def rows (t : Store n) : Rows n := t.map Prod.snd

def Site.write (site : Site n) (key : String) (owner : Fin n) (p : Position) : Store n :=
  site.left ++ (key,owner,p) :: site.right

def find (key : String) : Store n → Option (Fin n × Site n)
  | [] => none
  | (k,x,p) :: rest =>
    if key = k then some (x,⟨[],p,rest⟩) else
      (find key rest).map fun r => (r.1,{r.2 with left := (k,x,p) :: r.2.left})

def address (t : Store n) (key : String) :=
  (find key t).map fun r => (r.1,r.2.right.length)

def initial (s : State n) (height : Nat) : Snapshot n :=
  ⟨s,⟨height,0,⟨0,0,0⟩⟩,[],⟨0,0,0,0,0,0⟩,fun _ => 0,[]⟩

def advance (v : Venue n) (s : Snapshot n) (height : Nat) :=
  sync s.farm height v.rate s.totals.stake 0

def post (v : Venue n) (s : Snapshot n) (y : Payment n) : Option (Snapshot n) :=
  if y.caller ≠ v.treasury ∧ 0 < y.amount then
    (Ledger.step y.auth s.ledger (operation v y)).map fun ledger =>
      {s with ledger, payments := s.payments ++ [y]}
  else none

def resize (s : Snapshot n) (f : Farm) (key : String) (x : Fin n)
    (c : Site n) (next : Nat) : Snapshot n :=
  let p := c.position
  let total := s.totals.stake
  {s with
    farm := {f with index := (accrue f.index total p).1},
    positions := c.write key x (updated f.index total p next),
    totals := move s.totals p.stake next}

def deposit (v : Venue n) (s : Snapshot n) (r : Request n)
    (key : String) (q : Nat) (c : Site n) :=
  post v (resize s (advance v s r.height) key r.caller c (c.position.stake + q))
    ⟨.stake,r.caller,q,r.auth⟩

def payout (v : Venue n) (s : Snapshot n) (r : Request n) (key : String) (c : Site n) :=
  let f := advance v s r.height
  let p := c.position
  let total := s.totals.stake
  let owed := updated f.index total p p.stake
  let q := reward v owed
  post v {s with
    farm := {f with index := (accrue f.index total p).1},
    positions := c.write key r.caller (claim owed v.tick),
    totals := {s.totals with distributed := s.totals.distributed + q}}
    ⟨.claim,r.caller,q,r.auth⟩

def attempt (v : Venue n) (s : Snapshot n) (r : Request n) : Option (Snapshot n) :=
  match r.action with
  | .syncSlot =>
    if s.farm.slot ≤ r.height then some {s with farm := advance v s r.height} else none
  | .fundRewards q =>
    if 0 < q ∧ s.farm.slot ≤ r.height ∧ v.tick ∣ q then
      post v {s with
        farm := sync s.farm r.height v.rate s.totals.stake q,
        totals := {s.totals with funded := s.totals.funded + q},
        funds := put s.funds r.caller q} ⟨.fund,r.caller,q,r.auth⟩
    else none
  | .stake k q =>
    if 0 < q ∧ s.farm.slot ≤ r.height then
      match find k s.positions with
      | none => deposit v s r k q ⟨[],fresh (advance v s r.height).index,s.positions⟩
      | some (owner,site) => if owner = r.caller then deposit v s r k q site else none
    else none
  | .unstake k q =>
    match find k s.positions with
    | none => none
    | some (owner,site) =>
      if owner = r.caller ∧ 0 < q ∧ s.farm.slot ≤ r.height ∧ q ≤ site.position.stake then
        post v (resize s (advance v s r.height) k r.caller site (site.position.stake - q))
          ⟨.unstake,r.caller,q,r.auth⟩
      else none
  | .claim k =>
    match find k s.positions with
    | none => none
    | some (owner,site) =>
      if owner = r.caller ∧ s.farm.slot ≤ r.height then payout v s r k site else none

def commit (v : Venue n) (s : Snapshot n) (r : Request n) := (attempt v s r).getD s

def run (v : Venue n) (s : Snapshot n) (requests : List (Request n)) :=
  requests.foldl (commit v) s"""


if __name__ == "__main__":
    check(FARM.read_text(), MODEL.read_text())
    print("Farm positions, reward index, stake, budget and distributions match the Lean projection")
    print("Reviewed farm entry points, position lookup and transfer routes match FarmCalls and FarmJournal")
