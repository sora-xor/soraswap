"""Bind the access-log scanner and both actual stderr paths to Lean.

Python supplies the URI userinfo match spans, URL parse results, nested
regex captures and invalid UTF-8 recovery. The separate Lean scanner
handles the second regex on the formatted message, including delimiters,
key decoding and the order of suppression and length truncation.
"""
from __future__ import annotations

import ast
from collections import Counter
from functools import cache
import json
import re
import sys

from check_privacy import ROOT, assigned, check_wire_guard, function, only, same, writes

CONSOLE = ROOT / "scripts/serve_contract_console.py"
TRADER = ROOT / "scripts/serve_trader_ui.py"
MODEL = ROOT / "formal/SoraSwap/AccessLog.lean"


def match(actual, expected, name):
    if ast.dump(actual) != ast.dump(expected):
        raise ValueError(f"review access log {name}")


@cache
def unicode_classes():
    # Unicode lowercasing in this policy subsequently drops all non-ASCII.
    spaces = []
    exceptions = {}
    for point in range(sys.maxunicode + 1):
        char = chr(point)
        if char.isspace():
            spaces.append(point)
        if point >= 128:
            lowered = char.lower()
            if len(lowered) == 1 and not lowered.isascii():
                continue
            retained = re.sub("[^a-z0-9]", "", lowered)
            if retained:
                exceptions[point] = retained
    return spaces, exceptions


def sink(module, name, expected):
    cls = only((d for d in module.body if isinstance(d, ast.ClassDef) and d.name == name), name)
    if (cls.decorator_list or [ast.unparse(b) for b in cls.bases] != ["BaseHTTPRequestHandler"]
            or any(isinstance(x, ast.FunctionDef) and x.name in {"log_error", "log_request", "address_string"}
                   for x in cls.body)):
        raise ValueError(f"review {name} logging dispatch")
    logger = function(module, "log_message")
    rebound = any(isinstance(x, ast.Attribute) and isinstance(x.ctx, (ast.Store, ast.Del))
                  and x.attr in {"log_message", "log_error", "log_request", "address_string",
                                 "redact_access_log_message", "emit_access_log", "print_startup",
                                 "console_line_safe"} for x in ast.walk(module))
    if logger not in cls.body or writes(module, "log_message") or rebound:
        raise ValueError("unreviewed access logger binding")
    match(logger, ast.parse(expected).body[0], name)


def startup(module, *, trader):
    main = function(module, "main")
    lib = "contract_console." if trader else ""
    path = lib + "print_startup"
    if len(writes(main, "signers")) != 1 or not same(assigned(main, "signers"),
            lib + "build_signer_bindings(REPO_ROOT, signer_assignments, authority_assignments, "
            "auto_discover=not args.no_auto_signers)"):
        raise ValueError("startup must use the configured profiles")
    events = []
    for node in ast.walk(main):
        if not isinstance(node, ast.Call):
            continue
        target = ast.unparse(node.func)
        if target == "print":
            if (len(node.args) != 1 or not isinstance(node.args[0], ast.Constant)
                    or any(k.arg != "file" or ast.unparse(k.value) != "sys.stderr" for k in node.keywords)):
                raise ValueError("unreviewed startup output")
        elif target == path:
            if (len(node.args) != 2 or ast.unparse(node.args[0]) != "signers"
                    or not isinstance(node.args[1], ast.JoinedStr)):
                raise ValueError("startup record must use the full registry")
            if node.keywords and not same(node, path + "(signers, f'  - {issue}', error=True)"):
                raise ValueError("review startup error sink")
            events.append(bool(node.keywords))
        elif target.endswith(".write"):
            raise ValueError("direct startup write")
    if sorted(events) != [False, False, False, True]:
        raise ValueError("review browser startup records")


def project(console: str, trader: str) -> str:
    c, t = ast.parse(console), ast.parse(trader)
    check_wire_guard(c)
    if (sum(isinstance(d, ast.Import) and ast.unparse(d) == "import serve_contract_console as contract_console"
            for d in t.body) != 1 or writes(t, "contract_console")):
        raise ValueError("unexpected trader redactor binding")
    startup(c, trader=False)
    startup(t, trader=True)
    sink(c, "ContractConsoleHandler", CONSOLE_LOG)
    sink(t, "TraderUiHandler", TRADER_LOG)
    nodes = list(ast.walk(c))
    assignments = Counter(x.id for x in nodes if isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del)))
    # The policy is a set. Prevent in-place changes or lifting it into an
    # alias by allowing just the two membership tests in this module.
    references = {x for x in nodes if isinstance(x, ast.Name) and x.id == "SENSITIVE_REQUEST_KEYS"
                  and isinstance(x.ctx, ast.Load)}
    reads = {x.comparators[0] for x in nodes if isinstance(x, ast.Compare) and len(x.ops) == 1
             and isinstance(x.ops[0], ast.In) and x.comparators[0] in references}
    if len(reads) != 2 or references != reads:
        raise ValueError("unreviewed access to the shared sensitive-key set")
    count = assigned(c, "ACCESS_LOG_QUERY_VALUE_CHARS")
    if (not isinstance(count, ast.Constant) or type(count.value) is not int or count.value < 0
            or assignments["ACCESS_LOG_QUERY_VALUE_CHARS"] != 1):
        raise ValueError("review access log truncation threshold")
    policy = assigned(c, "SENSITIVE_REQUEST_KEYS")
    if not isinstance(policy, ast.Set) or assignments["SENSITIVE_REQUEST_KEYS"] != 1:
        raise ValueError("expected a literal set of classified fields")
    keys = sorted(ast.literal_eval(policy))
    source = MODEL.with_name("PrivacySource.lean").read_text()
    if "\ndef requestKeys : List String :=\n  " + json.dumps(keys) + "\n" not in source:
        raise ValueError("access log key policy diverged from PrivacySource")

    callback = function(c, "replace_query_value")
    rule = only((e for e in ast.walk(callback) if isinstance(e, ast.Compare)), "truncation condition")
    op = {ast.Gt: (">", ">"), ast.GtE: (">=", "≥"), ast.Lt: ("<", "<"), ast.LtE: ("<=", "≤")}.get(type(rule.ops[0]))
    if not op:
        raise ValueError("unsupported log comparison")
    for d in ast.parse(HELPERS.replace("@op", op[0])).body:
        if isinstance(d, ast.Assign):
            name = d.targets[0].id
            if assignments[name] != 1:
                raise ValueError(f"review regex binding {name}")
            match(assigned(c, name), d.value, name)
        else:
            fn = only((n for n in nodes if isinstance(n, ast.FunctionDef) and n.name == d.name), d.name)
            if fn not in c.body or assignments[d.name]:
                raise ValueError(f"review log helper binding {d.name}")
            match(fn, d, d.name)
    spaces, exceptions = unicode_classes()
    space = only(re.findall(r"(\[[\d,\s]+\])\.contains c\.toNat", PROJECTION), "space class")
    if ast.literal_eval(space) != spaces or exceptions != {304: "i", 8490: "k"}:
        raise ValueError("review Unicode whitespace and ASCII normalization")
    return PROJECTION.replace("@limit", str(count.value)).replace("@op", op[1])


def check(console: str, trader: str, model: str):
    program = project(console, trader)
    lean = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S).strip()
    preamble, marker, rest = lean.partition("abbrev Text")
    if (preamble.split() != "import SoraSwap.FieldNames namespace SoraSwap.AccessLog open Privacy.Source".split()
            or lean.count("namespace Projection") != 1 or not (marker + rest).startswith(program)):
        raise ValueError("review the AccessLog projection")


CONSOLE_LOG = r'''def log_message(self, fmt: str, *args: Any) -> None:
    line = f"[contract-console] {self.address_string()} - {redact_access_log_message(fmt % args)}\n"
    emit_access_log(self.state.signers, line)'''

TRADER_LOG = r'''def log_message(self, fmt: str, *args: Any) -> None:
    line = f"[trader-ui] {self.address_string()} - {contract_console.redact_access_log_message(fmt % args)}\n"
    contract_console.emit_access_log(self.state.contract_console_state.signers, line)'''

HELPERS = r'''def console_line_safe(signers: dict[str, SignerBinding], line: str) -> bool:
    """Screen a complete formatted record, including its terminating newline."""
    try:
        raw = line.encode("utf-8")
        if len(raw) > MAX_UPSTREAM_RESPONSE_BYTES:
            return False
        views = (raw, urllib.parse.unquote_to_bytes(raw),
                 urllib.parse.unquote_to_bytes(raw.replace(b"+", b" ")))
        for signer in signers.values():
            config = {"account": {"private_key": signer.private_key}}
            if signer.basic_auth is not None:
                login, password = signer.basic_auth
                config["basic_auth"] = {"web_login": login, "password": password}
            for view in dict.fromkeys(views):
                assert_output_has_no_credentials(view, config, secret_files=[], protect_prefixes=True)
    except (ConfigError, ValueError):
        return False
    return True


def emit_access_log(signers: dict[str, SignerBinding], line: str) -> None:
    if console_line_safe(signers, line):
        sys.stderr.write(line)


def print_startup(signers: dict[str, SignerBinding], message: str, *, error: bool = False) -> None:
    line = message + "\n"
    if console_line_safe(signers, line):
        if error:
            sys.stderr.write(line)
        else:
            sys.stdout.write(line)


SENSITIVE_KEY_ASSIGNMENT_RE = re.compile(
    (
        r"""(?<![?&#A-Za-z0-9_-])"""
        r"""(?:"([^"]{1,64})"|'([^']{1,64})'|([A-Za-z][A-Za-z0-9_-]{0,64}))\s*[:=]"""
    ),
    re.IGNORECASE,
)

SENSITIVE_FREEFORM_KEY_RE = re.compile(
    (
        r"""(?<![?&#A-Za-z0-9_-])"""
        r"""(private\s+key|api\s+token|access\s+token|refresh\s+token|api\s+key|bearer\s+token|client\s+secret)\s*[:=]"""
    ),
    re.IGNORECASE,
)

SENSITIVE_CLI_FLAG_RE = re.compile(r"""(?<![A-Za-z0-9_-])--?([A-Za-z][A-Za-z0-9_-]{0,64})(?:=|\s+)""")

def _normalized_request_key(key: object) -> str:
    return re.sub(r"[^a-z0-9]", "", str(key).lower())

def sensitive_request_key(key: object) -> bool:
    return _normalized_request_key(key) in SENSITIVE_REQUEST_KEYS

def string_contains_sensitive_key(raw_value: str) -> bool:
    decoded = urllib.parse.unquote_plus(raw_value)
    if not decoded:
        return False
    if url_value_contains_credentials(decoded):
        return True
    for match in SENSITIVE_KEY_ASSIGNMENT_RE.finditer(decoded):
        key = next((group for group in match.groups() if group is not None), "")
        if sensitive_request_key(key):
            return True
    for match in SENSITIVE_FREEFORM_KEY_RE.finditer(decoded):
        if sensitive_request_key(match.group(1)):
            return True
    for match in SENSITIVE_CLI_FLAG_RE.finditer(decoded):
        if sensitive_request_key(match.group(1)):
            return True
    return False

def query_value_contains_sensitive_key(raw_value: str) -> bool:
    return string_contains_sensitive_key(raw_value)

def url_value_contains_credentials(raw_value: str) -> bool:
    for match in re.finditer(r"\b[a-z][a-z0-9+.-]*://[^\s\"']+", raw_value, re.IGNORECASE):
        try:
            parsed = urllib.parse.urlsplit(match.group(0))
        except ValueError:
            continue
        if parsed.username or parsed.password:
            return True
    return False

def redact_access_log_message(message: str) -> str:
    message = re.sub(
        r"\b([a-z][a-z0-9+.-]*://)[^/\s:@?#]+(?::[^/\s@?#]*)?@",
        r"\1[redacted]@",
        message,
        flags=re.IGNORECASE,
    )

    def replace_query_value(match: re.Match[str]) -> str:
        separator, raw_key, raw_value = match.groups()
        decoded_key = urllib.parse.unquote_plus(raw_key)
        if sensitive_request_key(decoded_key) or query_value_contains_sensitive_key(raw_value):
            return f"{separator}{raw_key}=[redacted]"
        if len(raw_value) @op ACCESS_LOG_QUERY_VALUE_CHARS:
            return f"{separator}{raw_key}=[truncated:{len(raw_value)}]"
        return match.group(0)

    return re.sub(r"([?&])([^=&\s\"]+)=([^&\s\"]*)", replace_query_value, message)'''

PROJECTION = r'''abbrev Text := List Char

namespace Projection

def limit : Nat := @limit

def space (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 28, 29, 30, 31, 32, 133, 160, 5760, 8192, 8193, 8194, 8195,
   8196, 8197, 8198, 8199, 8200, 8201, 8202, 8232, 8233, 8239, 8287, 12288].contains c.toNat

def lower (c : Char) :=
  if c.toNat = 304 then 'i' else if c.toNat = 8490 then 'k' else c.toLower

def normalize (s : String) :=
  FieldNames.project (String.ofList (s.toList.map lower))

def sensitive (s : String) := requestKeys.contains (normalize s)

def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def unquote : Text → List UInt8
  | [] => []
  | '+' :: rest => 32 :: unquote rest
  | '%' :: a :: b :: rest =>
    match hex a, hex b with
    | some hi, some lo => (16 * hi + lo).toUInt8 :: unquote rest
    | _, _ => 37 :: unquote (a :: b :: rest)
  | c :: rest => (String.singleton c).toUTF8.data.toList ++ unquote rest

structure Matches where
  urls : List (String × String)
  assignments : List String
  freeform : List String
  flags : List String

structure Host where
  repair : List UInt8 → String
  matchesOf : String → Matches

def decode (h : Host) (s : String) :=
  let bytes := unquote s.toList
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some text => text
  | none => h.repair bytes

def nested (h : Host) (raw : String) :=
  let text := decode h raw
  let m := h.matchesOf text
  !text.isEmpty && (m.urls.any (fun (u, p) => !u.isEmpty || !p.isEmpty) ||
    m.assignments.any sensitive || m.freeform.any sensitive || m.flags.any sensitive)

structure Field where
  key : String
  value : String
  deriving DecidableEq

def hidden (h : Host) (f : Field) := sensitive (decode h f.key) || nested h f.value

inductive Release
  | redacted
  | truncated (length : Nat)
  | clear (value : String)
  deriving DecidableEq

def release (h : Host) (f : Field) :=
  if hidden h f then Release.redacted
  else if f.value.length @op limit then .truncated f.value.length
  else .clear f.value

def render : Release → String
  | .redacted => "[redacted]"
  | .truncated n => "[truncated:" ++ toString n ++ "]"
  | .clear s => s

def visible (h : Host) (f : Field) : Field := ⟨f.key, render (release h f)⟩

def separator (c : Char) := c == '?' || c == '&'
def inValue (c : Char) := c != '&' && !space c && c != '"'
def inKey (c : Char) := c != '=' && inValue c

inductive Cursor
  | plain
  | key (sep : Char) (rev : Text)
  | value (sep : Char) (key : String) (rev : Text)

def pair (sep : Char) (f : Field) : Text := sep :: f.key.toList ++ '=' :: f.value.toList

def emit (h : Host) : Cursor → Text
  | .plain => []
  | .key sep rev => sep :: rev.reverse
  | .value sep name rev => pair sep (visible h ⟨name, String.ofList rev.reverse⟩)

def scan (h : Host) (state : Cursor) : Text → Text
  | [] => emit h state
  | c :: rest =>
    let again := fun _ : Unit =>
      if separator c then scan h (.key c []) rest else c :: scan h .plain rest
    match state with
    | .plain => again ()
    | .key sep rev =>
      if c = '=' ∧ rev ≠ [] then scan h (.value sep (String.ofList rev.reverse) []) rest
      else if inKey c then scan h (.key sep (c :: rev)) rest
      else emit h state ++ again ()
    | .value sep name rev =>
      if inValue c then scan h (.value sep name (c :: rev)) rest
      else emit h state ++ again ()

inductive Part
  | text (s : String)
  | userinfo (scheme credentials : String)

def scrub (parts : List Part) : Text :=
  parts.flatMap fun part => match part with
  | .text s => s.toList
  | .userinfo scheme _ => (scheme ++ "[redacted]@").toList

inductive Handler
  | console | trader

def write (handler : Handler) (client : String) (body : Text) :=
  let tag := match handler with
    | .console => "[contract-console] "
    | .trader => "[trader-ui] "
  tag ++ client ++ " - " ++ String.ofList body ++ "\n"

def log (h : Host) (handler : Handler) (client : String) (parts : List Part) :=
  write handler client (scan h .plain (scrub parts))

end Projection
'''


if __name__ == "__main__":
    check(CONSOLE.read_text(), TRADER.read_text(), MODEL.read_text())
    print("Console and trader access log sinks and query filters match the Lean projection")
