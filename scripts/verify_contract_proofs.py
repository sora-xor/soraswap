#!/usr/bin/env python3
"""Check nonempty, source-bound Kotodama proof reports for the complete bundle."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import tempfile
import tomllib
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

import proof_clauses
from contract_toolchain import load_project

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = Path("iroha.contracts.toml")
POLICY = Path("formal/contracts.toml")
ASSET_ROOTS = Path("formal/asset_roots.toml")
WRITES = {"transfer", "mint", "burn", "register"}


@dataclass(frozen=True)
class Snapshot:
    manifest: bytes
    policy: bytes
    asset_roots: bytes
    sources: dict[Path, bytes]

    @classmethod
    def read(cls, root: Path) -> Snapshot:
        # Keep the exact bytes so inventory, report digests and public function
        # discovery all use one revision, even across parallel checker runs.
        return cls((root / MANIFEST).read_bytes(), (root / POLICY).read_bytes(),
                   (root / ASSET_ROOTS).read_bytes(),
                   {p: p.read_bytes() for p in (root / "contracts").rglob("*.ko")})

    def origins(self) -> dict[str, list[str]]:
        """Reviewed public callers per action. Lean checks these against the expanded plans."""
        inventory = tomllib.loads(self.asset_roots.decode())
        if inventory.keys() != tomllib.loads(self.policy.decode()).keys():
            raise ValueError("asset root inventory differs from contract coverage")
        out = {op: [] for op in sorted(WRITES)}
        for contract, actions in inventory.items():
            if (not re.fullmatch(r"\w+\.\w+", contract) or not isinstance(actions, dict)
                    or not actions.keys() <= WRITES):
                raise ValueError(f"{contract}: invalid asset root inventory")
            for op, names in actions.items():
                if (not isinstance(names, list) or not names or
                        any(not isinstance(fn, str) or not re.fullmatch(r"\w+", fn) for fn in names)
                        or names != sorted(set(names))):
                    raise ValueError(f"{contract}: invalid {op} entrypoints")
                out[op].extend(f"{contract}.{name}" for name in names)
        return {op: sorted(names) for op, names in out.items()}

    def verify_current(self, root: Path) -> None:
        # This catches changes still present at completion. It is not a lock
        # on the filesystem or a guarantee about the compiler's imports.
        current = Snapshot.read(root)
        if current != self:
            changed = [str(p.relative_to(root)) for p in self.sources.keys() | current.sources.keys()
                       if self.sources.get(p) != current.sources.get(p)]
            if self.manifest != current.manifest:
                changed.append(str(MANIFEST))
            if self.policy != current.policy:
                changed.append(str(POLICY))
            if self.asset_roots != current.asset_roots:
                changed.append(str(ASSET_ROOTS))
            raise ValueError(f"verification inputs changed during replay: {', '.join(sorted(changed))}")


def source_hash(source: bytes) -> str:
    # iroha_crypto::Hash::prehashed reserves the bottom bit as a marker.
    digest = bytearray(hashlib.blake2b(source, digest_size=32).digest())
    digest[-1] |= 1
    return digest.hex()


def specification_hash(units: list[dict]) -> str:
    """Pin the reviewed claims independently of certificate search and line numbers."""
    claims = sorted(
        (unit["name"], unit["kind"], claim["id"], claim["kind"], claim["title"])
        for unit in units for claim in unit["obligations"]
    )
    return hashlib.sha256(json.dumps(claims, separators=(",", ":")).encode()).hexdigest()


def require_asset_postconditions(contract: str, roots: set[str], units: list[dict]) -> dict[str, int]:
    """Require a checked public postcondition even for callers that delegate every write."""
    expected = {fn for fn in roots if fn.startswith(contract + ".")}
    checked = {
        f"{contract}.{unit['name']}": sum(
            claim["kind"] == "ensures" and claim["status"] == "proved"
            for claim in unit["obligations"]
        )
        for unit in units if unit["kind"] == "kotoage"
    }
    if missing := {name for name in expected if not checked.get(name)}:
        raise ValueError(f"missing public asset postconditions for {', '.join(sorted(missing))}")
    return checked


def mask_literals(source: str) -> tuple[str, list[str]]:
    # Mask strings while recognizing calls and comments. Restore their original
    # text in the reviewed arguments, including registration names.
    strings = []

    def mask(match):
        if match[0].startswith('"'):
            strings.append(match[0])
            return f'@{len(strings) - 1}@'
        return ' '

    code = re.sub(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"', mask, source, flags=re.S)
    return code, strings


def function_bodies(source: str) -> list[tuple[str | None, str]]:
    code, _ = mask_literals(source)
    declarations = list(re.finditer(r'\bfn\s+(\w+)\s*\(|\b(hajimari|kaizen)\s*\(', code))
    names = [None, *(m[1] or m[2] for m in declarations)]
    offsets = [0, *(m.start() for m in declarations), len(code)]
    return [(name, code[lo:hi]) for name, lo, hi in zip(names, offsets, offsets[1:])]


SUPPLY_CHECK = re.compile(r"""
    \{ \s* let \s+ definition \s* = \s* ledger \s* :: \s* query \s* :: \s* asset_definition \s*
    \( \s* (\w+) \s* \) \s* \. \s* expect \s* \( \s* \w+ \s* :: \s* \w+ \s* \) \s* ;
    \s* require \s* \( \s* definition \s* \. \s* total_quantity \s* <= \s* issued \s* ,
    \s* \w+ \s* :: \s* \w+ \s* \) \s* ; \s* \} \s* $""", re.X)


def supply_reads(source: str) -> dict[str, str]:
    """Recognize the reviewed bound on the issued supply. See IssuedSupply.lean."""
    found = {}
    for name, body in function_bodies(source):
        if not re.search(r'\btotal_quantity\b', body):
            continue
        read = SUPPLY_CHECK.search(body)
        if not name or name in found or not read or len(re.findall(r'\btotal_quantity\b', body)) != 1:
            raise ValueError(f"{name}: unreviewed supply lookup")
        found[name] = read[1]
    return found


def scale_reads(source: str) -> dict[str, str]:
    """Recognize the reviewed definition lookup and full-precision fallback."""
    found = {}
    supply = supply_reads(source)
    query = r'\bledger\s*::\s*query\s*::\s*asset_definition\s*\('
    binding = r'\blet\s+definition\s*=\s*'
    scale = r'\.\s*numeric_scale\b'
    lookup = re.compile(binding + query + r'([^;]+?)\)\s*\.\s*expect\s*\('
                        r'\s*\w+\s*::\s*\w+\s*,?\s*\)\s*;')
    fallback = re.compile(r'\bdefinition\s*' + scale + r'\s*\.\s*unwrap_or\s*\(\s*28\s*\)')
    for name, body in function_bodies(source):
        if name in supply or not re.search(query, body) and not re.search(scale, body):
            continue
        read = lookup.search(body)
        if (not name or name in found or not read or not fallback.search(body, read.end())
                or any(len(re.findall(pattern, body)) != 1 for pattern in (query, binding, scale))):
            raise ValueError(f"{name}: unreviewed definition lookup or numeric scale")
        found[name] = re.sub(r'\s+', '', read[1])
    return found


def effects(source: str) -> dict[str, list[str]]:
    """Inventory direct writes and their arguments, independent of generated proofs."""
    code, strings = mask_literals(source)
    function = None
    found = {}
    for match in re.finditer(
        r'\bfn\s+(\w+)\s*\(|\b(hajimari|kaizen)\s*\(|'
        r'\bledger\s*::\s*asset\s*::\s*(\w+)\s*\(', code
    ):
        fn, special, op = match.groups()
        if op is None:
            function = fn or special
        elif op not in {"balance", "total_supply"}:
            if function is None or op not in {"mint", "transfer", "burn", "register"}:
                raise ValueError(f"unclassified ledger operation {op}")
            args = code[match.end():].partition(';')[0].strip()
            if not args.endswith(")"):
                raise ValueError(f"unexpected shape of {op} in {function}")
            args = re.sub(r"\s+", "", args[:-1]).rstrip(",")
            args = re.sub(r"@(\d+)@", lambda m: strings[int(m[1])], args)
            found.setdefault(function, []).append(f"{op}({args})")
    return found


# These are the direct permission transitions covered by NativePermissions.
# Keep the expected owner, target and artifact independent of the source.
@dataclass(frozen=True)
class Delegation:
    owner: str
    owner_error: str
    target: str
    argument: str
    alias: str
    callee: str


DELEGATIONS = {
    "dlmm.dlmm_router": Delegation("RouterOwner", "RouterOwnerMismatch", "PoolContract",
                                  "pool_contract", "DlmmPool", "dlmm.dlmm_pool"),
    "launchpad.liquidity_executor": Delegation("ExecutorOwner", "ExecutorOwnerMismatch",
                                              "PoolContract", "pool_contract", "DlmmPool", "dlmm.dlmm_pool"),
    "launchpad.sale_factory": Delegation("FactoryOwner", "OwnerMismatch", "SeedExecutorContract",
                                         "executor_contract", "LiquidityExecutor", "launchpad.liquidity_executor"),
    "dlmm_hooks.hook_manager": Delegation("HookManagerOwner", "OwnerMismatch", "HookManagerRouterContract",
                                         "router_contract", "DlmmRouter", "dlmm.dlmm_router"),
}
TRIGGER_GRANTS = {
    "dlmm.dlmm_pool": ("CanModifyTriggerMetadata", "soraswap_range_governor_tick", "native_range_governor_tick"),
    "dlmm_hooks.hook_manager": ("CanModifyTriggerMetadata", "soraswap_twamm_tick", "native_twamm_tick"),
    "perps.perps_engine": ("CanModifyTriggerMetadata", "soraswap_perps_lifecycle_tick", "native_lifecycle_tick"),
    "escrow.conditional_escrow": ("CanExecuteTrigger", "soraswap_escrow_settle", "native_by_call_settle"),
}


@dataclass(frozen=True)
class Images:
    """One local build, in dependency order. Keep full bytes for literal comparison."""
    files: dict[str, dict[str, str]]
    dependencies: dict[str, list[str]]

    @classmethod
    def read(cls, contracts: list[dict], root: Path) -> Images:
        files, dependencies = {}, {}
        for item in contracts:
            name, path = item["name"], root / item["artifact"]
            if name in files:
                raise ValueError(f"duplicate contract image {name}")
            logical = path.relative_to(root).as_posix()
            if (not re.fullmatch(r"artifacts/compiled/\w+/\w+\.to", logical, re.ASCII)
                    or path.resolve() != path or not path.is_file()):
                raise ValueError(f"{name}: invalid local artifact path {logical}")
            if logical != "artifacts/compiled/" + name.replace(".", "/") + ".to":
                raise ValueError(f"{name}: artifact path does not match the contract key")
            data = path.read_bytes()
            if not data:
                raise ValueError(f"{name}: empty local artifact")
            expected = [DELEGATIONS[name].callee] if name in DELEGATIONS else []
            if item.get("depends_on", []) != expected or any(key not in files for key in expected):
                raise ValueError(f"{name}: unreviewed manifest imports")
            dependencies[name] = expected
            files[name] = {"path": logical, "artifact_hex": data.hex()}
        return cls(files, dependencies)

    def check(self, name: str, subject: dict) -> None:
        if subject.get("artifact_hex") != self.files[name]["artifact_hex"]:
            raise ValueError(f"{name}: compared bytecode differs from local artifact")
        if subject.get("imports") != [self.files[dep] for dep in self.dependencies[name]]:
            raise ValueError(f"{name}: linker inputs differ from local dependencies")

    def plan(self) -> str:
        """Derive typed names independently of the paths and edges read by Lean."""
        def key(name: str) -> str:
            if not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", name):
                raise ValueError(f"invalid compared contract key {name!r}")
            space, contract = name.split(".")
            return "⟨" + json.dumps(space) + ", " + json.dumps(contract) + "⟩"

        specs = []
        for name in self.files:
            deps = ", ".join(key(child) for child in self.dependencies[name])
            specs.append(f"⟨{key(name)}, [{deps}]⟩")
        return "def catalog : SoraSwap.ImageCatalog.Plan := [\n  " + ",\n  ".join(specs) + "]"

    @staticmethod
    def lean_hex(code: str) -> str:
        # C10 fixes the ABI at bytes 16..47. Keep the CNTR marker separate
        # so the kernel can compare the prefix without unpacking the body.
        if len(code) < 104:
            return json.dumps(code)
        parts = (code[:32], code[32:96], code[96:104], code[104:])
        return "(" + " ++ ".join(map(json.dumps, parts)) + ")"

    def file_declaration(self) -> str:
        rows = ["⟨" + json.dumps(r["path"]) + ", " + self.lean_hex(r["artifact_hex"]) + "⟩"
                for r in self.files.values()]
        return "def files : List SoraSwap.ComparedImages.Image := [" + ",\n".join(rows) + "]"

    def projection(self, subjects: dict[str, dict]) -> str:
        """Express both sides separately. Lean compares literal strings by reduction."""
        if subjects.keys() != self.files.keys():
            raise ValueError("compared image inventory differs from manifest")
        names = list(self.files)

        def image(record):
            return "⟨" + json.dumps(record["path"]) + ", " + self.lean_hex(record["artifact_hex"]) + "⟩"

        edges, indices, reports = [], [], []
        for name, file in self.files.items():
            subject = subjects[name]
            self.check(name, subject)
            edges.append([self.files[dep]["path"] for dep in self.dependencies[name]])
            indices.extend(names.index(dep) for dep in self.dependencies[name])
            actual = image(dict(path=file["path"], artifact_hex=subject["artifact_hex"]))
            imports = ", ".join(map(image, subject["imports"]))
            reports.append(f"⟨{actual}, [{imports}]⟩")
        return "\n".join([
            "import SoraSwap.ImageCatalog",
            "open SoraSwap.ComparedImages",
            self.file_declaration(),
            "def edges : List (List String) := " + json.dumps(edges),
            "def compared : List Report := [" + ",\n".join(reports) + "]",
            "theorem allImages : Closed files edges compared :=",
            f"  closed {indices} (by decide +kernel) rfl rfl rfl",
            self.plan(),
            "theorem namedImages : SoraSwap.ImageCatalog.Catalog catalog files compared :=",
            "  SoraSwap.ImageCatalog.certify (by decide +kernel) rfl allImages",
        ])

    def verify(self, subjects: dict[str, dict], directory: Path) -> None:
        path = directory / "Images.lean"
        path.write_text(self.projection(subjects))
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                       cwd=ROOT / "formal", check=True)


def permission_tokens(source: str) -> list[str]:
    masked, literals = mask_literals(source)
    return [literals[int(t[1:-1])] if len(t) > 2 and t.startswith("@") else t
            for t in re.findall(r"@\d+@|\w+|::|==|!=|>=|<=|\S", masked)]


def check_permissions(name: str, contract: str, source: str) -> None:
    """Match the reviewed first-release shapes. This is a source check, not a Ko parser."""
    tokens = permission_tokens(source)

    def require(fragment: str, scope=tokens) -> int:
        expected = permission_tokens(fragment)
        matches = [i for i, t in enumerate(scope) if t == expected[0] and scope[i:i+len(expected)] == expected]
        if len(matches) != 1:
            raise ValueError(f"{name}: changed permission control {fragment.strip().splitlines()[0]}")
        return matches[0]

    binding = DELEGATIONS.get(name)
    trigger = TRIGGER_GRANTS.get(name)
    uses = sum(tokens[i:i+4] == ["ledger", "::", "permission", "::"] for i in range(len(tokens)))
    if uses != 2 * int(binding is not None) + int(trigger is not None):
        raise ValueError(f"{name}: unreviewed permission operation")
    if name in {v.callee for v in DELEGATIONS.values()}:
        require("view fn execution_account() authorize(anyone) -> AccountId "
                "{ return context::seiyaku_subject(); }")
    if not (trigger or binding):
        return

    require("hajimari (")
    start = tokens.index("hajimari")
    first = tokens.index("{", start)
    depth = 0
    for end in range(first, len(tokens)):
        depth += int(tokens[end] == "{") - int(tokens[end] == "}")
        if depth == 0:
            break
    else:
        raise ValueError(f"{name}: unclosed constructor")
    constructor = tokens[first:end+1]

    def require_initialization(statement: str) -> None:
        # Only standalone top-level statements before any possible early return.
        # Prior validation blocks, such as the pool's optional cap checks, are fine.
        before = constructor[:require(statement, constructor)]
        if (before.count("{") - before.count("}") != 1 or before[-1] not in {"{", "}", ";"}
                or "return" in before):
            raise ValueError(f"{name}: conditional or bypassable permission initialization")

    if trigger:
        permission, target, handler = trigger
        payload = json.dumps({"name": permission, "payload": {"trigger": target}}, separators=(",", ":"))
        require_initialization(f"ledger::permission::grant(account: context::authority(), "
                               f"permission: Json::parse({json.dumps(payload)}),);")
        require(f"trigger {target} -> {handler} {{")

    if binding:
        b = binding
        artifact = b.callee.replace(".", "/")
        require(f'import seiyaku "../../artifacts/compiled/{artifact}.to" as {b.alias};')
        require(f"state AccountId {b.owner};")
        require(f"state bytes {b.target};")
        require(f"bytes {b.argument}", tokens[start:first])
        if any(constructor[i] == b.argument and (constructor[i+1] == "=" or
               (constructor[i+1] in "+-*/%" and constructor[i+2] == "="))
               for i in range(len(constructor)-2)):
            raise ValueError(f"{name}: reassignment of {b.argument}")
        for field, value in ((b.owner, "context::authority()"), (b.target, b.argument)):
            require_initialization(f"{field} = {value};")
            require(f"{field} =")
            if any(tokens[i] == field and tokens[i+1] in "+-*/%" and tokens[i+2] == "="
                   for i in range(len(tokens)-2)):
                raise ValueError(f"{name}: compound write to {field}")
        comma = "," if name == "launchpad.liquidity_executor" else ""
        require(f"fn assert_owner() {{ require({b.owner} == context::authority(), "
                f"{contract}Error::{b.owner_error}{comma}); }}")
        require(f"""
            kotoage fn set_nested_transfer_permission(Json transfer_permission, bool enabled,)
                authorize(Admin) {{
                assert_owner();
                require(transfer_permission.get_name(Name::parse("name")).unwrap_or(Name::parse("invalid"))
                    == Name::parse("CanTransferAsset"), {contract}Error::InvalidTransferPermission,);
                let grantee = {b.alias}::at(address: {b.target}).execution_account();
                if enabled {{
                    ledger::permission::grant(account: grantee, permission: transfer_permission);
                }} else {{
                    ledger::permission::revoke(account: grantee, permission: transfer_permission);
                }}
            }}
        """)


def contract_set(sources: dict[Path, bytes], contracts: list[dict], required: dict) -> None:
    listed = {item["source"] for item in contracts}
    if set(sources) != listed or len(listed) != len(contracts):
        raise ValueError("every .ko source must appear exactly once in iroha.contracts.toml")
    if set(required) != {item["name"] for item in contracts}:
        raise ValueError("proof coverage and contract manifest disagree")
    for item in contracts:
        policy = required[item["name"]]
        source = sources[item["source"]].decode()
        check_permissions(item["name"], policy["seiyaku"], source)
        if scale_reads(source) != policy.get("scale_reads", {}):
            raise ValueError(f"{item['name']}: unreviewed precision source")
        if supply_reads(source) != policy.get("supply_reads", {}):
            raise ValueError(f"{item['name']}: unreviewed supply source")
        sites = effects(source)
        if sites != policy["effects"] or not set(sites).issubset(policy["units"]):
            raise ValueError(f"{item['name']}: unreviewed asset operations or missing proof unit")


def check_subject(report: dict, path: Path, policy: dict, source: bytes) -> dict:
    subject = report["subject"]
    if (report["schema"] != "iroha.proof_report.v1" or subject["kind"] != "seiyaku"
            or subject["name"] != policy["seiyaku"] or subject["source"] != path.as_posix()
            or subject["source_hash"] != source_hash(source)):
        raise ValueError(f"{path}: wrong proof subject or stale report")
    checkers = {c["name"]: c for c in report["checkers"]}
    if (len(checkers) != len(report["checkers"])
            or checkers["kotodama-kernel"]["status"] != "checked"):
        raise ValueError(f"{path}: missing or duplicate checker")
    return checkers


def declarations(source: bytes) -> str:
    return re.sub(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"', " ", source.decode(), flags=re.S)


def public_functions(source: bytes) -> set[str]:
    code = declarations(source)
    return {fn or special for fn, special in re.findall(
        r'^\s*(?:(?:kotoage|view)\s+fn\s+(\w+)|(hajimari|kaizen))\s*\(', code, re.M)}


def import_gaps(roots: set[str], dependencies: dict[str, set[str]],
                missing: set[str]) -> dict[str, set[str]]:
    """Locally compared asset callers with at least one open imported function.

    Include read-only dependencies too. A caller's amounts and eligibility
    can depend on a view even if that view makes no asset writes of its own.
    """
    public = dependencies.keys()
    if not roots <= public or not missing <= public or any(
            not targets <= public for targets in dependencies.values()):
        raise ValueError("unaccounted public function in import coverage")
    return {root: gaps for root in sorted(roots - missing)
            if (gaps := dependencies[root] & missing)}


def comparison_inventory(source: bytes) -> tuple[list[str], set[str]]:
    """Mandatory aspects of every complete execution in this bundle's ABI."""
    code = declarations(source)
    states = re.findall(r"^\s*state\b[^;]*?\s+(\w+)\s*;", code, re.M)
    if len(states) != len(set(states)) or len(states) != len(re.findall(r"^\s*state\b", code, re.M)):
        raise ValueError("unreviewed durable state declaration")
    helpers = set(re.findall(r"^\s*fn\s+(\w+)\s*\(", code, re.M))
    return [
        "the bytecode returns wherever the source returns",
        "the bytecode returns only where the source returns",
        "the bytecode rejects with the error of the source",
        "the result is the source result",
        *(f"`{name}` is left as the source leaves it" for name in sorted(states)),
        "the queued ledger effects are those of the source",
    ], helpers


def complete_comparison(titles: list[str], required: list[str], helpers: set[str]) -> bool:
    """One complete caller, optionally preceded by one independently checked helper."""
    def complete(group: list[str]) -> bool:
        for optional in ("each arithmetic branch decision follows from its premise",
                         "every number the bytecode uses as a machine word is enumerated"):
            if group and group[0] == optional:
                group = group[1:]
        return group == required

    if not titles or not all(isinstance(title, str) for title in titles):
        return False
    private = re.match(r"private `(\w+)`: ", titles[0])
    if private:
        prefix = private.group()
        split = next((i for i, t in enumerate(titles) if not t.startswith(prefix)), len(titles))
        if private[1] not in helpers or not complete([t[len(prefix):] for t in titles[:split]]):
            return False
        titles = titles[split:]
    return complete(titles)


def bytecode_coverage(report: dict, path: Path, policy: dict, source: bytes) -> tuple[int, list[str]]:
    """Compare the compiler's list with this bundle's public declarations."""
    checker = check_subject(report, path, policy, source)["ivm-bytecode"]
    public = public_functions(source)
    units = [u for u in report["units"] if u["kind"] == "bytecode"]
    if not public or len(public) != len(units) or public != {u["name"] for u in units}:
        raise ValueError(f"{path}: bytecode report does not cover all public functions")
    required, helpers = comparison_inventory(source)
    missing = []
    for unit in units:
        claims = unit["obligations"]
        if not claims or any(c["kind"] != "bytecode" for c in claims):
            raise ValueError(f"{path}: invalid bytecode claims for {unit['name']}")
        if any(c["status"] != "proved" for c in claims):
            missing.append(unit["name"])
        elif not complete_comparison([c.get("title") for c in claims], required, helpers):
            raise ValueError(f"{path}: incomplete bytecode aspects for {unit['name']}")
    validated = len(units) - len(missing)
    if (checker["functions"] != dict(total=len(units), validated=validated)
            or checker["status"] != ("partial" if missing else "checked")):
        raise ValueError(f"{path}: inconsistent bytecode coverage")
    return validated, missing


@dataclass(frozen=True)
class Replay:
    source: int
    bytecode: int
    validated: int
    missing: tuple[str, ...]
    unsupported: int
    unknown: int
    refuted: int

    def require_complete(self) -> int:
        if self.missing:
            raise ValueError(f"incomplete bytecode correspondence for {', '.join(self.missing)}")
        return self.source + self.bytecode


def inspect_replay(report: dict, path: Path, policy: dict, version: str, *,
                   source: bytes, bytecode=False) -> Replay:
    """Validate every certificate and account for each unsuccessful comparison."""
    checkers = check_subject(report, path, policy, source)
    if checkers["lean"]["status"] != "checked" or checkers["lean"]["version"] != version:
        raise ValueError(f"{path}: required checkers did not succeed")
    validated, missing = bytecode_coverage(report, path, policy, source) if bytecode else (0, [])
    counts = {}
    source_units = []
    seen = set()
    unproved = Counter(unsupported=0, unknown=0, refuted=0)
    for unit in report["units"]:
        name = unit["name"]
        is_bytecode = unit["kind"] == "bytecode"
        if is_bytecode and not bytecode:
            raise ValueError(f"{path}: unexpected bytecode unit")
        if (not is_bytecode and name in counts) or not unit["obligations"]:
            raise ValueError(f"{path}: empty or duplicate proof unit {name}")
        if not is_bytecode:
            counts[name] = len(unit["obligations"])
            source_units.append(unit)
        for claim in unit["obligations"]:
            if claim["id"] in seen:
                raise ValueError(f"{path}: duplicate claim in {name}")
            seen.add(claim["id"])
            if is_bytecode and claim["status"] in unproved and claim["certificate"] is None:
                unproved[claim["status"]] += 1
                continue
            cert = claim.get("certificate") or {}
            if (claim["status"] != "proved"
                    or not re.fullmatch("[0-9a-f]{64}", cert.get("digest", ""))
                    or cert.get("nodes", 0) < 1):
                raise ValueError(f"{path}: missing or rejected proof in {name}")
    if not seen or counts != policy["units"]:
        raise ValueError(f"{path}: proof coverage changed, got {counts}")
    actual = specification_hash(source_units)
    if actual != policy["specification_sha256"]:
        raise ValueError(f"{path}: review changed claims before accepting specification_sha256 {actual}")
    proved = len(seen) - sum(unproved.values())
    if report["totals"] != dict(proved=proved, **unproved):
        raise ValueError(f"{path}: inconsistent proof totals")
    statements = sum(counts.values())
    return Replay(statements, proved - statements, validated, tuple(missing), **unproved)


def check_report(report: dict, path: Path, policy: dict, version: str, *, source: bytes, bytecode=False) -> int:
    return inspect_replay(report, path, policy, version, source=source, bytecode=bytecode).require_complete()


_THEOREM = re.compile(
    rb"^theorem\s+([a-zA-Z0-9_]+)\s+:\s+Kotodama\.Valid\s+\1\.obligation\s+:=\s+"
    rb"Kotodama\.check_sound\s+_\s+\1\.certificate\s+\(by decide \+kernel\)$",
    re.MULTILINE,
)


_SCHEMA_USE = re.compile(
    rb"-- (\w+) uses (\w+) with p1 onwards = \["
    rb"(?:FormulaId\([0-9]+\)(?:, FormulaId\([0-9]+\))*)?\]\n"
)
_OPENING = re.compile(rb"/-! `(\w+)`\n")
_DEFINITION = re.compile(
    rb"\nnoncomputable def\s+(\w+)\.(obligation|certificate)\s+:\s+Kotodama\.(Obligation|Certificate)\s+:="
)
_HEADER = b"import Kotodama\n\nset_option maxRecDepth 100000\n"


def export_records(body: bytes):
    """Follow the exporter grammar. Text inside a comment cannot declare a proof."""
    if not body.startswith(_HEADER):
        raise ValueError("missing Lean export header")
    pos = len(_HEADER)
    while pos < len(body):
        if body[pos] == 10:
            pos += 1
            continue
        use = _SCHEMA_USE.match(body, pos)
        if use:
            yield use[1], use[2], use[0].count(b"FormulaId("), use[0]
            pos = use.end()
            continue
        opening = _OPENING.match(body, pos)
        if not opening:
            raise ValueError(f"unexpected Lean export at byte {pos}")
        name = opening[1]
        close = body.find(b"-/", opening.end())
        if close < 0 or body.find(b"/-", opening.end(), close) >= 0:
            raise ValueError("unterminated or nested Lean export comment")
        start = close + 2
        at = body.find(b"\ntheorem ", start)
        proof = _THEOREM.match(body, at + 1) if at >= 0 else None
        if proof is None or proof[1] != name:
            raise ValueError(f"missing or malformed Lean certificate theorem for {name!r}")
        # Only the exporter emits these definitions. Check their names and
        # reject extra comment delimiters before counting a declaration.
        if any(body.find(mark, start, at) >= 0 for mark in (b"/-", b"-/", b"--")):
            raise ValueError("unexpected comment inside Lean certificate")
        definitions = list(_DEFINITION.finditer(body, start, at))
        if [m.groups() for m in definitions] != [
            (name, b"obligation", b"Obligation"), (name, b"certificate", b"Certificate")
        ]:
            raise ValueError(f"missing Lean certificate definition for {name!r}")
        # Retain the exporter's node table, assumptions, goal and actual
        # Lean obligation. Proof search can choose a different certificate.
        yield name, None, 0, body[pos:definitions[1].start()]
        pos = proof.end()


def exported_claims(body: bytes, bytecode: bool) -> tuple[list[str], str]:
    """Require an actual kernel theorem at the start of every proved aspect."""
    groups = []
    schemas = {}
    previous = None
    number = 0
    transcript = hashlib.sha256()
    for name, schema, arity, statement in export_records(body):
        transcript.update(len(statement).to_bytes(8, "big"))
        transcript.update(statement)
        if not bytecode:
            if schema is not None:
                raise ValueError("unexpected schema reference for source proof")
            groups.append(name.decode("ascii"))
            continue
        # First use immediately annotates its real theorem. A later use
        # occupies a new proof number and must name that previous schema.
        if schema == name:
            if name != previous or name in schemas:
                raise ValueError("schema annotation without a new Lean theorem")
            schemas[name] = arity
            continue
        group, _, suffix = name.rpartition(b"_")
        if not groups or groups[-1] != group.decode("ascii"):
            groups.append(group.decode("ascii"))
            schemas.clear()
            number = 0
        number += 1
        if suffix != str(number).encode() or (schema is not None and schemas.get(schema) != arity):
            raise ValueError(f"invalid Lean proof sequence or schema use for {name!r}")
        previous = name if schema is None else None
    if not groups or len(set(groups)) != len(groups):
        raise ValueError("missing or duplicate Lean certificate group")
    return groups, transcript.hexdigest()


def check_exports(report: dict, directory: Path) -> dict[str, str]:
    """Every proved source claim and bytecode aspect must have actual Lean output."""
    files = set()
    records = {"source": [], "bytecode": []}
    for unit in report["units"]:
        bytecode = unit["kind"] == "bytecode"
        stem = report["subject"]["name"] + "_" + unit["name"] + ("_bytecode" if bytecode else "")
        if not re.fullmatch(r"[a-zA-Z0-9_]+", stem):
            raise ValueError("invalid proof export name")
        expected = []
        indices = Counter()
        for claim in unit["obligations"]:
            private = bytecode and re.match(r"private `(\w+)`: ", claim["title"])
            prefix = stem + (f"_private_{private[1]}" if private else "")
            if claim["status"] == "proved":
                expected.append(f"{prefix}_{indices[prefix]}")
            indices[prefix] += 1
        if not expected:
            continue
        path = directory / (stem + ".lean")
        if path in files or path.is_symlink() or not path.is_file():
            raise ValueError(f"missing or duplicate Lean export for {stem}")
        files.add(path)
        actual, digest = exported_claims(path.read_bytes(), bytecode)
        if actual != expected:
            raise ValueError(f"Lean exports do not match the proved obligations for {stem}")
        # Bind ordered claims to ordered theorem groups. In particular a
        # truncated final group can have perfectly consecutive proof numbers.
        claims = [(c["id"], c["kind"], c["title"]) for c in unit["obligations"]
                  if c["status"] == "proved"]
        records["bytecode" if bytecode else "source"].append((stem, claims, digest))
    if set(directory.iterdir()) != files:
        raise ValueError("unexpected Lean export files")
    return {kind: hashlib.sha256(json.dumps(sorted(rows), separators=(",", ":")).encode()).hexdigest()
            for kind, rows in records.items() if rows}


# With the queued-ledger mode, public entrypoints must also work on top
# of earlier pending effects. Executable reads keep their own snapshot.
QUEUED_ASSUMPTIONS = (
    "ledger statements are about the effects this invocation queues; network fees, "
    "admission fees and triggers are applied outside it",
    "public method proofs allow arbitrary queued balances and totals at entry; "
    "executable reads use the nonnegative invocation snapshot",
)


# Every public call may assume the contract invariants, because deployment establishes them
# and each writer keeps them. An instance upgraded in place from other code has no such
# start. No contract here declares a `kaizen`, so that upgrade would not prove them either.
DEPLOYED_ASSUMPTION = (
    "the instance was first deployed with this code, or its previous code maintained the same "
    "invariants (this seiyaku declares no kaizen)"
)


def deployment(source: bytes) -> list[str]:
    """The premise belongs to exactly the contracts that declare an invariant."""
    clauses = proof_clauses.annotations(source.decode()).values()
    return [DEPLOYED_ASSUMPTION] if any(c.kind == "contract" for c in clauses) else []


def check_deployment(report: dict, path: Path, source: bytes) -> None:
    premises = [a for a in report.get("assumptions", ()) if a.startswith("the instance was ")]
    if premises != deployment(source):
        raise ValueError(f"{path}: unexpected deployment assumption")


def check_queued(report: dict, exports: Path, path: Path, policy: dict, version: str, *,
                 source: bytes) -> int:
    """Require the same reviewed source claims over arbitrary pending balances and totals."""
    if report.get("assumptions") != [*deployment(source), *QUEUED_ASSUMPTIONS]:
        raise ValueError(f"{path}: unexpected queued ledger assumptions")
    count = check_report(report, path, policy, version, source=source)
    digests = check_exports(report, exports)
    if digests != {"source": policy.get("queued_obligations_sha256")}:
        raise ValueError(f"{path}: review queued_obligations_sha256 for {digests['source']}")
    return count


def check_obligations(path: Path, actual: dict[str, str], policy: dict, *, bytecode: bool) -> None:
    """Check complete exports independently of the report's own certificate summaries."""
    for kind in (("source", "bytecode") if bytecode else ("source",)):
        field = f"{kind}_obligations_sha256"
        if kind not in actual or actual[kind] != policy.get(field):
            raise ValueError(f"{path}: review changed Lean statements for {field} {actual.get(kind)}")


@dataclass(frozen=True)
class CheckedContract:
    name: str
    replay: Replay
    compared: list[str]
    claims: dict[str, int]
    coverage: proof_clauses.Coverage
    subject: dict


def arguments() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("koto", type=Path)
    parser.add_argument("checker", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--bytecode", action="store_true",
                      help="require complete bytecode correspondence and the full image proof suite")
    mode.add_argument("--c10-compare", type=Path, metavar="BUILD_ROOT",
                      help="check all source, queued and bytecode proofs against a staged C10 build")
    parser.add_argument("--image-evidence", type=Path, metavar="JSON",
                        help="also bind an offline instance and artifact observation to --bytecode")
    parser.add_argument("--network-id", help="independently expected network of the offline observation")
    args = parser.parse_args()
    if (args.image_evidence is None) != (args.network_id is None) or (
            args.image_evidence is not None and not args.bytecode):
        parser.error("--image-evidence and --network-id require each other and --bytecode")
    return args


def main() -> None:
    args = arguments()
    snapshot = Snapshot.read(ROOT)
    project, contracts = load_project(ROOT / MANIFEST)
    if project != tomllib.loads(snapshot.manifest.decode()):
        raise ValueError("contract manifest changed while loading project")
    required = tomllib.loads(snapshot.policy.decode())
    contract_set(snapshot.sources, contracts, required)
    from check_asset_access import graph, imports, verify
    from check_image_evidence import Observation, verify_images
    import check_code_flow
    import check_c10

    staged = args.c10_compare is not None
    # Imports in the contracts are relative to their source files. Run both
    # Koto passes against the same copy that supplied the compiled images.
    source_root = args.c10_compare.resolve() if staged else ROOT
    compare = args.bytecode or staged

    def read_images() -> Images:
        if staged:
            return check_c10.read_build(snapshot, source_root)
        # Keep original manifest paths. load_project has already resolved symlinks.
        return Images.read(project["contracts"], ROOT)

    if staged:
        check_code_flow.review(args.checker.resolve().parents[1])
    images = read_images() if compare else None
    observation = None
    if args.image_evidence is not None:
        observation = Observation.read(args.image_evidence, images, args.network_id)

    nodes = graph(snapshot)
    dependencies = imports(nodes)
    asset_roots = set().union(*snapshot.origins().values())
    version = (args.checker / "lean-toolchain").read_text().strip().split(":v")[-1]
    discriminant = str(project["profiles"]["local"]["chain_discriminant"])
    (ROOT / "tmp").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="lean-", dir=ROOT / "tmp") as directory:
        def run(item) -> CheckedContract:
            path = item["source"].relative_to(ROOT)
            source = snapshot.sources[item["source"]]
            output = Path(directory) / (item["name"] + ".lean.json")
            exports = Path(directory) / item["name"]
            exports.mkdir()
            base = [str(args.koto.resolve()), "verify", str(path), "--source-root", str(source_root),
                    "--chain-discriminant", discriminant, "--lean", str(args.checker.resolve())]
            command = [*base, "--report", str(output), "--emit-lean", str(exports)]
            if images is not None:
                command += ["--bytecode", "--include-artifacts"]
            result = subprocess.run(command, cwd=source_root, check=False)
            # koto returns failure on an incomplete comparison even if Lean
            # checked every available certificate. Only collect those gaps
            # when the report itself is current, consistent and checked.
            if result.returncode and (not compare or not output.is_file()):
                result.check_returncode()
            report = json.loads(output.read_text())
            if images is not None:
                images.check(item["name"], report["subject"])
            check_deployment(report, path, source)
            replay = inspect_replay(report, path, required[item["name"]],
                                    version, source=source, bytecode=compare)
            claims = require_asset_postconditions(item["name"], asset_roots, report["units"])
            digests = check_exports(report, exports)
            check_obligations(path, digests, required[item["name"]],
                              bytecode=compare and not replay.missing)
            prefix = item["name"] + "."
            calls = {fn.removeprefix(prefix): [f.removeprefix(prefix) for f in node.calls
                                              if f.startswith(prefix)]
                     for fn, node in nodes.items() if fn.startswith(prefix)}
            coverage = proof_clauses.check(item["name"], path, source.decode(), report["units"], calls,
                                           required[item["name"]]["effects"])
            if not replay.missing:
                result.check_returncode()
            # Keep separate reports and export trees. A proof for the invocation
            # snapshot alone cannot stand in for arbitrary queued balances.
            queued = Path(directory) / (item["name"] + ".queued")
            queued.mkdir()
            pending = Path(directory) / (item["name"] + ".queued.json")
            subprocess.run([*base, "--queued-ledger", "--report", pending, "--emit-lean", queued],
                           cwd=source_root, check=True)
            extra = json.loads(pending.read_bytes())
            check_queued(extra, queued, path, required[item["name"]], version, source=source)
            proof_clauses.check(item["name"], path, source.decode(), extra["units"], calls,
                                required[item["name"]]["effects"])
            compared = [f"{item['name']}.{unit['name']}" for unit in report["units"]
                        if unit["kind"] == "bytecode" and unit["name"] not in replay.missing]
            return CheckedContract(item["name"], replay, compared, claims, coverage, report["subject"])

        with ThreadPoolExecutor(max_workers=3) as workers:
            results = list(workers.map(run, contracts))
        replays = [result.replay for result in results]
        counts = {name: n for result in results for name, n in result.claims.items()}
        posts = {name: row for result in results for name, row in result.coverage.posts.items()}
        clauses = sum(result.coverage.clauses for result in results)
        if images is not None:
            images.verify({r.name: r.subject for r in results}, Path(directory))

    snapshot.verify_current(ROOT)
    # Tie the actual checked source reports to all principal paths, including
    # the public functions that delegate a write through another contract.
    if not compare:
        verify(nodes, snapshot.origins(), dependencies, counts=counts, posts=posts)
    else:
        public = {f"{item['name']}.{fn}" for item in contracts
                  for fn in public_functions(snapshot.sources[item["source"]])}
        if public != dependencies.keys():
            raise ValueError("bytecode and call graph public declarations disagree")
        open_functions = set()
        for item, replay in zip(contracts, replays, strict=True):
            print(f"{item['name']} Lean checked {replay.source} source and {replay.bytecode} "
                  f"bytecode obligations. {replay.validated} functions fully compared.")
            if replay.missing:
                print(f"{item['name']} unproved functions {', '.join(replay.missing)}")
                open_functions.update(f"{item['name']}.{fn}" for fn in replay.missing)
        asset_missing = asset_roots & open_functions
        print(f"Local bytecode comparison covered {len(asset_roots) - len(asset_missing)} "
              f"of {len(asset_roots)} public functions reaching principal writes.")
        if asset_missing:
            print(f"Remaining asset callers include {', '.join(sorted(asset_missing))}")
        imported = import_gaps(asset_roots, dependencies, open_functions)
        print(f"Including all imported calls, bytecode comparison covered "
              f"{len(asset_roots - asset_missing) - len(imported)} of {len(asset_roots)} "
              "public functions reaching principal writes.")
        for root, gaps in imported.items():
            print(f"{root} still depends on {', '.join(sorted(gaps))}")
        snapshot.verify_current(ROOT)
        missing = sum(len(r.missing) for r in replays)
        total = sum(r.validated for r in replays) + missing
        compared = [name for result in results for name in result.compared]
        verify(nodes, snapshot.origins(), dependencies, compared=None if missing else compared,
               counts=counts, posts=posts)
        if missing:
            raise SystemExit(f"Bytecode correspondence incomplete for {missing} of {total} functions. "
                             f"Lean checked {sum(r.source for r in replays)} source and "
                             f"{sum(r.bytecode for r in replays)} bytecode obligations. "
                             f"Remaining bytecode obligations include "
                             f"{sum(r.unsupported for r in replays)} unsupported, "
                             f"{sum(r.unknown for r in replays)} unknown and "
                             f"{sum(r.refuted for r in replays)} refuted.")
        if args.bytecode:
            check_code_flow.review(args.checker.resolve().parents[1])
        print(check_c10.verify(images, snapshot, nodes, compared, source_root))
        if args.bytecode:
            # Keep the full gate's call-target, source-write and native image
            # obligations mandatory while their instruction witnesses migrate.
            print(check_code_flow.verify(images, snapshot, nodes, compared))
            verify_images(images, {r.name: r.subject for r in results}, snapshot, nodes,
                          compared, observation, args.checker)
            print("Lean checked the image, import, signed journal and native event proofs for this bundle.")
        else:
            check_code_flow.review(args.checker.resolve().parents[1])
            print("The focused C10 comparison excludes the full bytecode gate's legacy and native image proofs.")
        print(f"Lean matched {len(compared)} compared functions to the public plans and their imports.")
        if observation is not None:
            observation.verify_current()
            print(observation.summary())
    snapshot.verify_current(ROOT)
    if images is not None:
        if images != read_images():
            raise ValueError("local artifacts changed during replay")
        print(f"Lean matched all {len(images.files)} local artifacts and "
              f"{sum(map(len, images.dependencies.values()))} imported images byte for byte.")
    print(f"Lean also checked all {sum(r.source for r in replays)} source obligations "
          "with arbitrary queued balances and supplies.")
    print(f"Matched all {clauses} source clauses to checked claims at their original locations.")
    print(proof_clauses.summary(posts, asset_roots))
    print(f"Lean checked public postcondition coverage at all {len(asset_roots)} principal entrypoints.")
    count = sum(r.require_complete() for r in replays)

    ops = Counter(op.partition('(')[0] for entry in required.values()
                  for group in entry["effects"].values() for op in group)
    print(f"Lean checked {count} obligations across {len(contracts)} contracts. Direct writes {dict(ops)}")


if __name__ == "__main__":
    main()
