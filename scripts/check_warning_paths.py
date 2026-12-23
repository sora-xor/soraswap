# SPDX-License-Identifier: Apache-2.0
"""Bind the two Python path recognizers and signer displays to WarningPaths.

The reviewed source fragment is fixed by AST shape and the DiagnosticText and
SignerDiagnostics checks. The finite Unicode whitespace table is also tested
against Python. See formal/WARNING_PATHS.md for the language/host boundary.
"""
from __future__ import annotations

import ast
from hashlib import sha256
import re
from textwrap import dedent

import check_diagnostic_text as diagnostic
import check_signer_diagnostics as signer

CONSOLE = diagnostic.CONSOLE
MODEL = diagnostic.MODEL.with_name("WarningPaths.lean")


def tree(node):
    return ast.dump(node, include_attributes=False)


def expect(node, source):
    if tree(node) != tree(ast.parse(dedent(source)).body[0]):
        raise ValueError("changed warning path source or publication")


def unique(scope, kind, name):
    nodes = [n for n in scope.body if isinstance(n, kind) and getattr(n, "name", None) == name]
    if len(nodes) != 1 or nodes[0].decorator_list:
        raise ValueError(f"expected a unique undecorated {name}")
    return nodes[0]


def source_checks(source):
    app = ast.parse(source)
    expected = {"warning_path_name", "redact_local_warning_paths", "redact_diagnostic_text",
                "signer_snapshot", "load_signer_binding", "ContractConsoleState",
                "REPO_ROOT", "LOCAL_RUNTIME_PATH_RE", "LOCAL_USER_PATH_RE", "Path", "re", "str"}
    singles = {"REPO_ROOT", "LOCAL_RUNTIME_PATH_RE", "LOCAL_USER_PATH_RE"}
    owners = {}
    # Reject duplicate bindings even if they occur below the reviewed definition.
    for node in ast.walk(app):
        if isinstance(node, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name in expected and (node not in app.body or node.name in singles
                    or node.name in {"Path", "str", "re"} or isinstance(node, ast.AsyncFunctionDef)):
                raise ValueError(f"shadowed function {node.name}")
        if isinstance(node, ast.Name) and node.id in expected and not isinstance(node.ctx, ast.Load):
            matches = [stmt for stmt in app.body if isinstance(stmt, ast.Assign) and stmt.targets == [node]]
            if node.id not in singles or node.id in owners or len(matches) != 1:
                raise ValueError(f"rebound {node.id}")
            owners[node.id] = matches[0]
    if owners.keys() != singles:
        raise ValueError("missing warning path declarations")
    expect(owners["REPO_ROOT"], "REPO_ROOT = Path(__file__).resolve().parent.parent")
    imports = [node for node in ast.walk(app) if isinstance(node, (ast.Import, ast.ImportFrom))
               if any((a.asname or a.name.split(".")[0]) in expected or a.name == "*" for a in node.names)]
    if [tree(node) for node in imports] != [tree(n) for n in ast.parse("import re\nfrom pathlib import Path").body]:
        raise ValueError("review warning path helper imports")
    snapshot = unique(app, ast.FunctionDef, "signer_snapshot")
    expect(snapshot, """
        def signer_snapshot(signer: SignerBinding) -> dict[str, Any]:
            return {
                "configured": signer.configured,
                "config_path": signer.config_path.name if signer.config_path else None,
                "authority": signer.authority,
                "torii_url": signer.torii_url,
                "network_id": signer.network_id,
                "chain_discriminant": signer.chain_discriminant,
                "call_enabled": signer.can_call,
                "basic_auth_configured": signer.basic_auth is not None,
                "source": signer_source_label(signer.source),
                "warnings": [redact_local_warning_paths(warning) for warning in signer.warnings],
            }
    """)
    state = unique(app, ast.ClassDef, "ContractConsoleState")
    method = unique(state, ast.FunctionDef, "load_environment")
    # The catalog overwrites snapshot.warnings. Pin the entire handler so
    # later concatenations cannot silently add a raw warning or change order.
    if sha256(ast.get_source_segment(source, method).encode()).hexdigest() != CATALOG:
        raise ValueError("review catalog warning override")
    for name in ("warning_path_name", "redact_local_warning_paths", "redact_diagnostic_text", "load_signer_binding"):
        unique(app, ast.FunctionDef, name)
    calls = [n for n in ast.walk(app) if isinstance(n, ast.Name) and n.id == "redact_local_warning_paths"]
    if len(calls) != 3:
        raise ValueError("review new warning path uses")
    diagnostic.check(source, diagnostic.SHELL.read_text(), diagnostic.MODEL.read_text())
    signer.check(source, signer.MODEL.read_text())


def equations(model):
    stripped = re.sub(r"/-.*?-/|--[^\n]*", "", model, flags=re.S)
    stripped = "\n".join(line.rstrip() for line in stripped.splitlines() if line.strip())
    return "\n\n".join(re.findall(
        r"^(?:abbrev|def|structure|inductive) [^\n]+(?:\n +[^\n]+)*", stripped, flags=re.M))


def interface(model, selectors):
    return "\n\n".join(d for d in equations(model).split("\n\n") if d.split()[1] in selectors)


DIAGNOSTIC_FIELDS = {"Piece", "Pass", "hidden", "literal", "Host", "rewritePath", "replacePath", "Host.paths", "render", "pass",
                     "order", "run", "redact", "clipped"}
SIGNER_FIELDS = {"Display", "snapshot", "publish"}


CATALOG = '09a01de748c3509dfe68acb17f2bda99eebef1a9c0cebeb05a8ffcd85ab1b548'

DIAGNOSTICS = r'''inductive Pass where
  | runtime | localPath | userinfo | bearer | assignment | flag | query
  deriving DecidableEq

def order : List Pass :=
  [.runtime,.localPath,.userinfo,.bearer,.assignment,.flag,.query]

inductive Piece where
  | gap (text : String)
  | hit (lead sep value : String)
  deriving DecidableEq

structure Host where
  iroha : String
  repo : String
  repoName : String
  parent : String
  basename : String → String
  scan : Pass → String → List Piece

def rewritePath (key value : List Char) : Nat → List Char → List Char
  | 0, xs => xs
  | _+1, [] => []
  | n+1, c :: cs =>
    if key.isPrefixOf (c :: cs) && !key.isEmpty then
      value ++ rewritePath key value n ((c :: cs).drop key.length)
    else c :: rewritePath key value n cs

def replacePath (x key value : String) :=
  String.ofList (rewritePath key.toList value.toList x.length x.toList)

def Host.paths (h : Host) (x : String) :=
  let first := replacePath x h.iroha "../iroha"
  let second := replacePath first h.repo h.repoName
  replacePath second h.parent ".."

def hidden : Pass → String → String → String → Bool
  | .runtime,_,_,_ | .localPath,_,_,_ => false
  | .userinfo,_,_,_ | .bearer,_,_,_ | .query,_,_,_ => true
  | .assignment,k,s,v => assignment k s v
  | .flag,f,_,_ => sensitive (String.ofList (f.toList.dropWhile (· == '-')))

def literal (p : Pass) : Piece → String
  | .gap x => x
  | .hit k s v => k ++ s ++ v ++ if p = .userinfo then "@" else ""

def render (h : Host) (p : Pass) : Piece → String
  | .gap x => x
  | .hit k s v =>
    if hidden p k s v then
      k ++ s ++ "[redacted]" ++ if p = .userinfo then "@" else ""
    else match p with
      | .runtime => "[runtime-path]/" ++ h.basename v
      | .localPath => "[local-path]/" ++ h.basename v
      | _ => literal p (.hit k s v)

def pass (h : Host) (p : Pass) (x : String) :=
  String.join ((h.scan p x).map (render h p))

def run (h : Host) (ps : List Pass) (x : String) := ps.foldl (fun y p => pass h p y) x

def redact (h : Host) (x : String) := run h order (h.paths x)

def clipped (h : Host) (x : String) := String.ofList ((redact h x).toList.take 512)'''


SIGNER = r'''structure Display where
  visible : Visible
  authority : Option String → String
  warnings : List String → String

def snapshot (d : Display) (s : Secrets) (report : Report) :=
  let field := fun k =>
    if k = "signer.authority" then d.authority report.1
    else if k = "[redact_local_warning_paths(warning) for warning in signer.warnings]"
      then d.warnings report.2
    else d.visible.field k
  project Source.snapshot { d.visible with field := field } s

def publish (d : Display) (s : Secrets) (p : Flags) (o : Outcome) :=
  (load p o).map (snapshot d s)'''


PROJECTION = r'''abbrev Text := List Char

inductive Kind where
  | runtime | localPath
  deriving DecidableEq

def roots : Kind → List String
  | .runtime => ["/private/var/folders/", "/var/folders/", "/private/tmp/", "/tmp/"]
  | .localPath => ["/Users/", "/home/"]

def whitespace (x : Char) : Bool :=
  let n := x.toNat
  decide ((9 ≤ n ∧ n ≤ 13) ∨ (28 ≤ n ∧ n ≤ 32) ∨ (8192 ≤ n ∧ n ≤ 8202)) ||
    [133,160,5760,8232,8233,8239,8287,12288].contains n

def body (x : Char) : Bool :=
  !(whitespace x || ['"', ',', '}', ']'].contains x)

def boundary (prev : Option Char) : Bool :=
  !prev.any (fun x => x.isAlphanum || x == ':' || x == '/')

def matchesRoot (root : String) (xs : Text) : Bool :=
  root.toList.isPrefixOf xs && (xs.drop root.length).head?.any body

def selected (k : Kind) (prev : Option Char) (xs : Text) : Bool :=
  boundary prev && (roots k).any (fun r => matchesRoot r xs)

def lastPart : Text → Text
  | [] => []
  | '/' :: xs => lastPart xs
  | '.' :: '/' :: xs => lastPart xs
  | ['.'] => []
  | c :: cs => c :: cs.takeWhile (· != '/')

def basename (s : String) :=
  String.ofList (lastPart s.toList.reverse).reverse

def home (s : String) : Bool :=
  match (s.toList.splitOn '/').filter (fun part => part != [] && part != ['.']) with
  | [root,_] => s.toList.head? == some '/' && (root == "Users".toList || root == "home".toList)
  | _ => false

def visibleName (s : String) := if home s then "[user]" else basename s

def matched (c : Char) (cs : Text) := c :: cs.takeWhile body

def lex (k : Kind) : Nat → Option Char → Text → List Piece
  | 0, _, xs => [.gap (String.ofList xs)]
  | _+1, _, [] => []
  | n+1, prev, c :: cs =>
    if selected k prev (c :: cs) then
      let path := matched c cs
      .hit "" "" (String.ofList path) ::
        lex k n path.getLast? (cs.dropWhile body)
    else .gap (String.singleton c) :: lex k n (some c) cs

def scan (k : Kind) (s : String) := lex k (s.length + 1) none s.toList

def instantiate (h : Host) : Host :=
  { h with
    basename := visibleName
    scan := fun p x => match p with
      | .runtime => scan .runtime x
      | .localPath => scan .localPath x
      | _ => h.scan p x }

def stage : Kind → Pass
  | .runtime => .runtime
  | .localPath => .localPath

def scrub (h : Host) (k : Kind) (x : String) :=
  DiagnosticText.pass (instantiate h) (stage k) x

def runtime (h : Host) (x : String) := scrub h .runtime (h.paths x)

def warning (h : Host) (x : String) := scrub h .localPath (runtime h x)

def display (h : Host) (d : Display) : Display :=
  { d with warnings := fun xs => d.warnings (xs.map (warning h)) }

inductive Paired (k : Kind) : Option Char → Text → Option Char → Text → Prop
  | endOf (p q : Option Char) : Paired k p [] q []
  | plain {p q c xs ys} :
      selected k p (c :: xs) = false → selected k q (c :: ys) = false →
      Paired k (some c) xs (some c) ys → Paired k p (c :: xs) q (c :: ys)
  | path {p q a b xs ys} :
      selected k p (a :: xs) = true → selected k q (b :: ys) = true →
      visibleName (String.ofList (matched a xs)) = visibleName (String.ofList (matched b ys)) →
      Paired k (matched a xs).getLast? (xs.dropWhile body)
        (matched b ys).getLast? (ys.dropWhile body) →
      Paired k p (a :: xs) q (b :: ys)

inductive AliasEdits (a b : Text) : Text → Text → Prop
  | done : AliasEdits a b [] []
  | plain {c : Char} {xs ys : Text} :
      a.isPrefixOf (c :: xs) = false → b.isPrefixOf (c :: ys) = false →
      AliasEdits a b xs ys → AliasEdits a b (c :: xs) (c :: ys)
  | replace {xs ys : Text} :
      a ≠ [] → b ≠ [] → AliasEdits a b xs ys → AliasEdits a b (a ++ xs) (b ++ ys)

def label : Kind → String
  | .runtime => "[runtime-path]/"
  | .localPath => "[local-path]/"

def beforeParent (h : Host) (x : String) :=
  replacePath (replacePath x h.iroha "../iroha") h.repo h.repoName

inductive Related : Host → String → Host → String → Prop where
  | parents {h u : Host} {x y : String} :
      AliasEdits h.parent.toList u.parent.toList
        (beforeParent h x).toList (beforeParent u y).toList → Related h x u y
  | runtime {h u : Host} {x y : String} :
      Paired .runtime none (h.paths x).toList none (u.paths y).toList → Related h x u y
  | localPath {h u : Host} {x y : String} :
      Paired .localPath none (runtime h x).toList none (runtime u y).toList → Related h x u y
  | chain {h u v : Host} {x y z : String} :
      Related h x u y → Related u y v z → Related h x v z

inductive Warnings (h u : Host) : List String → List String → Prop
  | nil : Warnings h u [] []
  | cons {x y : String} {xs ys : List String} :
      Related h x u y → Warnings h u xs ys → Warnings h u (x::xs) (y::ys)'''


def check(source, model, diagnostic_text=None, signer_model=None):
    if (model.count("namespace Projection") != 1 or equations(model) != PROJECTION
            or interface(diagnostic.MODEL.read_text() if diagnostic_text is None else diagnostic_text,
                         DIAGNOSTIC_FIELDS) != DIAGNOSTICS
            or interface(signer.MODEL.read_text() if signer_model is None else signer_model,
                         SIGNER_FIELDS) != SIGNER):
        raise ValueError("review changed warning path equations or interfaces")
    source_checks(source)


if __name__ == "__main__":
    check(CONSOLE.read_text(), MODEL.read_text())
    print("Checked warning aliases, path patterns, callbacks and publication against WarningPaths")
