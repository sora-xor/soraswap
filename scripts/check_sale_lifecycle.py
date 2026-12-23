# SPDX-License-Identifier: Apache-2.0
"""Bind SaleFactory closure, status, slot repair and tick selection to Lean.

The input book is dense, with nonzero reverse indices exactly for open
sales. Absent reverse entries use the sentinel zero. The last stale forward
slot is outside the active range. Assume accurate times, authenticated roles,
correct quantities, representable arithmetic and atomic storage.
"""
import re
from string import Template

import check_sale_issuance as issuance
from contract_projection import reviewed_tokens
from check_asset_access import declarations
from verify_contract_proofs import ROOT, permission_tokens as tokens

CONTRACT = issuance.CONTRACT
MODEL = ROOT / "formal/SoraSwap/SaleLifecycle.lean"


def project(source):
    # Also covers the initial table, open sale append, owner assignment,
    # admission bounds, claim window and sale existence check.
    # Compare the extracted operators as well as the surrounding Ko tokens.
    issuance.check(source, issuance.MODEL.read_text(), issuance.EXECUTOR.read_text())
    words = reviewed_tokens(source)
    table = declarations(words)
    grace = tokens("const int DEFAULT_SEED_GRACE_SLOTS = 3600; const int MAX_SEED_GRACE_SLOTS = 1000000;")
    if sum(words[i:i+len(grace)] == grace for i, w in enumerate(words) if w == "const") != 1:
        raise ValueError("review the seed grace period bounds")
    for name, count in {
        "SaleByIndex": 6, "SaleIndex": 4, "NextSaleIndex": 13, "SaleOwner": 3,
        "Closed": 10, "Successful": 8, "SeedDeadlineSlot": 4, "ClaimStartSlot": 6,
        "LaunchLifecycleNextSlot": 7, "LaunchLifecycleCursor": 5, "LaunchLifecycleMaxItems": 5,
        "LaunchLifecycleEnabled": 5, "LaunchLifecycleCadenceSlots": 5,
        "FactoryInitialized": 4, "LaunchLifecycleLastSlot": 4, "LaunchLifecycleLastProcessed": 4,
        "DEFAULT_SEED_GRACE_SLOTS": 2, "MAX_SEED_GRACE_SLOTS": 2,
        "release_sale_slot": 2, "close_sale_impl": 5, "SeedGraceSlots": 5, "SoftCap": 4, "Raised": 9,
    }.items():
        if words.count(name) != count:
            raise ValueError(f"unreviewed lifecycle use of {name}")

    def body(signature, fragment, *, prefix=False):
        name = signature.partition("(")[0]
        header = tokens("fn " + signature + " {")
        kind = "kotoage" if "authorize" in header else "private"
        start = next((i for i, w in enumerate(words) if w == "fn" and words[i+1] == name), None)
        if (start is None or table.get(name, ())[:1] != (kind,)
                or words[start:start+len(header)] != header):
            raise ValueError(f"review lifecycle signature or authority of {name}")
        expected = tokens(fragment.replace("E::", "SaleFactoryError::"))
        actual = table[name][2]
        if (actual[:len(expected)] if prefix else actual) != expected:
            raise ValueError(f"review lifecycle body of {name}")

    body("assert_sale_owner(Name sale)", """
        assert_sale_exists(sale: sale);
        require(SaleOwner.get(sale).unwrap_or(FactoryOwner) == context::authority(),
                E::SaleOwnerMismatch,);""")
    body("set_seed_grace_slots(int slots) authorize(Admin)", """
        assert_owner(); require(slots >= 1 && slots <= MAX_SEED_GRACE_SLOTS, E::InvalidSeedGrace);
        SeedGraceSlots = slots;""")
    body("release_sale_slot(Name sale)", """
        let slot = SaleIndex.remove(sale).expect(E::IndexCorrupt);
        let last = NextSaleIndex - 1;
        let moved = SaleByIndex.remove(last).expect(E::IndexCorrupt);
        if slot != last { SaleByIndex[slot] = moved; SaleIndex[moved] = slot; }
        NextSaleIndex = last;""")
    body("sale_due(Name sale) -> bool", "return context::block_height() >= ClaimStartSlot.get(sale).unwrap_or(0);")
    body("seed_deadline_passed(Name sale) -> bool", "return context::block_height() > SeedDeadlineSlot.get(sale).unwrap_or(0);")
    body("close_sale_impl(Name sale)", """
        assert_sale_exists(sale: sale);
        require(Closed.get(sale).unwrap_or(0) == 0, E::SaleClosed);
        Closed[sale] = 1;
        if Raised.get(sale).unwrap_or(zero_quantity()) >= SoftCap.get(sale).unwrap_or(zero_quantity()) {
            Successful[sale] = 1; SeedDeadlineSlot[sale] = context::block_height() + SeedGraceSlots;
        } else { Successful[sale] = 0; }
        release_sale_slot(sale: sale);""")
    body("close_sale(Name sale) authorize(Entry)", "assert_sale_owner(sale: sale); close_sale_impl(sale: sale);")
    body("close_due_sale(Name sale) authorize(anyone)", """
        assert_sale_exists(sale: sale);
        require(sale_due(sale: sale), E::SaleNotDue);
        close_sale_impl(sale: sale);""")
    body("finalize_sale_activation(Name sale, quantity claim_inventory_amount,) authorize(AssetOps) -> quantity", """
        assert_sale_owner(sale: sale);
        if Closed.get(sale).unwrap_or(0) == 0 { close_sale_impl(sale: sale); }""", prefix=True)

    body("configure_trigger_lifecycle(int cadence_slots, int max_items_per_tick, int enabled,) authorize(AssetOps)", """
        assert_owner(); require(cadence_slots > 0, E::InvalidCadence);
        require(max_items_per_tick > 0 && max_items_per_tick <= 16, E::InvalidMaxItems,);
        require(enabled == 0 || enabled == 1, E::InvalidEnabled);
        LaunchLifecycleCadenceSlots = cadence_slots;
        LaunchLifecycleMaxItems = max_items_per_tick;
        LaunchLifecycleEnabled = enabled;
        LaunchLifecycleNextSlot = context::block_height() + cadence_slots;
        ledger::trigger::set_enabled(trigger: Name::parse("soraswap_launchpad_lifecycle_tick"),
                                     enabled: enabled == 1,);""")
    tick = table.get("native_lifecycle_tick", (None, None, []))[2]
    if tick.count("range") != 1 or tick[tick.index("range") + 2] != "64":
        raise ValueError("review the lifecycle scan bound")
    bound = tick[tick.index("range") + 2]
    body("native_lifecycle_tick() authorize(AssetOps)", """
        if FactoryInitialized == 0 || LaunchLifecycleEnabled == 0 { return; }
        let current_slot = context::block_height();
        if LaunchLifecycleNextSlot > 0 && current_slot < LaunchLifecycleNextSlot { return; }
        var processed = 0;
        var cursor = LaunchLifecycleCursor;
        for _step in range(BOUND) {
            if processed < LaunchLifecycleMaxItems && NextSaleIndex > 1 {
                if cursor < 1 || cursor >= NextSaleIndex { cursor = 1; }
                require(SaleByIndex.contains(cursor), E::IndexCorrupt);
                let sale = SaleByIndex.get(cursor).unwrap_or(missing_name());
                if sale_due(sale: sale) { close_sale_impl(sale: sale); }
                else { cursor = cursor + 1; }
                processed = processed + 1;
            }
        }
        if cursor >= NextSaleIndex { cursor = 1; }
        LaunchLifecycleCursor = cursor;
        LaunchLifecycleLastSlot = current_slot;
        LaunchLifecycleLastProcessed = processed;
        LaunchLifecycleNextSlot = current_slot + LaunchLifecycleCadenceSlots;""".replace("BOUND", bound))
    return PROJECTION.substitute(bound=bound)


def check_custody(model):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + CUSTODY + "\n" not in code):
        raise ValueError("review the link between issuance, recorded payments and slot changes")


def check(source, model):
    code = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    if (code.count("namespace Projection") != 1 or '"' in code or "/-" in code or "-/" in code
            or "\n" + project(source) + "\n" not in code):
        raise ValueError("review the Lean sale lifecycle projection")
    check_custody(MODEL.with_name("SaleCustody.lean").read_text())
    if SHARED not in MODEL.with_name("CoverScan.lean").read_text():
        raise ValueError("review shared swap deletion and cursor normalization")


CUSTODY = """namespace Projection

structure Factory (n : Nat) where
  account : Fin n
  terms : Nat → SaleIssuance.Terms n
  grace : Nat

def config (f : Factory n) : Terms :=
  ⟨fun i => (f.terms i).start, fun i => (f.terms i).soft, fun i => (f.terms i).hard,
   f.grace, fun i => (f.terms i).owner.val⟩

def status (a : SaleIssuance.Status n) (names : List Nat) (b : Book) (id : Nat) :=
  { a with index := b.table.count + 1, fresh := decide (id ∉ names) }

def row (f : Factory n) (l : Ledger.State n) (b : Book) (id : Nat) : SaleIssuance.State n :=
  ⟨l, b.sale id, (f.terms id).supply⟩

def record (b : Book) (id : Nat) (s : Launchpad.Sale) :=
  { b with sale := fun x => if x = id then s else b.sale x }

def assigned (f : Factory n) (b : Book) (asset id : Nat) :=
  let s := b.sale id
  (if asset = (f.terms id).token then s.inventory + s.seed else 0) +
    (if asset = (f.terms id).payment then s.raised else 0)

def total (f : Factory n) (b : Book) (asset : Nat) (names : List Nat) :=
  (names.map (assigned f b asset)).sum

end Projection"""


SHARED = """def erase (b : Table) (i : Nat) : Table :=
  { count := b.count - 1
    slot := fun j => if j = b.count then 0 else if j = i then b.slot b.count else b.slot j
    index := fun id => if id = b.slot i then 0 else if id = b.slot b.count then i else b.index id }

def normal (last cursor : Nat) :=
  if cursor < 1 ∨ cursor > last then 1 else cursor"""


PROJECTION = Template("""namespace Projection

structure Terms where
  start : Nat → Nat
  soft : Nat → Nat
  hard : Nat → Nat
  grace : Nat
  owner : Nat → Nat

structure Book where
  table : Table
  sale : Nat → Launchpad.Sale
  cursor : Nat

def empty : Book :=
  ⟨⟨0, fun _ => 0, fun _ => 0⟩, fun _ => Launchpad.initial 0 0, 1⟩

def addSale (b : Book) (id : Nat) (s : Launchpad.Sale) : Book :=
  let next := b.table.count + 1
  { b with
    table :=
      { count := next
        slot := fun j => if j = next then id else b.table.slot j
        index := fun x => if x = id then next else b.table.index x }
    sale := fun x => if x = id then s else b.sale x }

def due (c : Terms) (now id : Nat) := decide (c.start id ≤ now)

def finish (c : Terms) (now id : Nat) (s : Launchpad.Sale) :=
  { s with phase := if c.soft id ≤ s.raised then .ready (now + c.grace) else .refundable }

def closeAt (c : Terms) (now : Nat) (b : Book) (i : Nat) : Book :=
  let id := b.table.slot i
  { b with
    table := erase b.table i
    sale := fun x => if x = id then finish c now id (b.sale id) else b.sale x }

def request (c : Terms) (now caller id : Nat) (byOwner : Bool) (b : Book) :=
  if b.table.index id ≠ 0 ∧ (if byOwner then c.owner id = caller else due c now id = true)
  then some (closeAt c now b (b.table.index id)) else none

def advance (c : Terms) (now : Nat) (b : Book) :=
  let i := normal b.table.count b.cursor
  if due c now (b.table.slot i) then { closeAt c now b i with cursor := i }
  else { b with cursor := i + 1 }

def scan (c : Terms) (now : Nat) : Nat → Book → Book × Nat
  | 0, b => (b, 0)
  | fuel+1, b =>
    if b.table.count = 0 then (b, 0)
    else
      let (next, n) := scan c now fuel (advance c now b)
      (next, n+1)

def tick (c : Terms) (now limit : Nat) (b : Book) :=
  let (next, n) := scan c now (min $bound limit) b
  ({ next with cursor := if next.cursor ≥ next.table.count + 1 then 1 else next.cursor }, n)

def enabled (init active : Bool) (next now : Nat) :=
  init && active && !(decide (0 < next ∧ now < next))

def run (c : Terms) (now limit cadence next : Nat) (init active : Bool) (b : Book) :=
  if enabled init active next now then
    let (r, count) := tick c now limit b
    some (r, count, now, now+cadence)
  else none

end Projection""")


if __name__ == "__main__":
    check(CONTRACT.read_text(), MODEL.read_text())
    print("SaleFactory owner and public closes, phase decision, slot removal and tick match Lean")
