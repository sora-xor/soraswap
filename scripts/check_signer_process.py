#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check signer child-process inputs, descriptor policy and production Git gates.

Read source only. The associated signer checks cover the command templates,
descriptor staging, client selection and reply handling. No client is opened.
"""
import ast
from hashlib import sha256
import json

from check_native_quantities import definitions, statements
from check_privacy import ROOT, assigned, function, only, rejects, same, same_target

CONSOLE = ROOT / "scripts/serve_contract_console.py"
AUTH = ROOT / "scripts/iroha_canonical_request_auth.py"
MODEL = ROOT / "formal/SoraSwap/SignerProcess.lean"


def launches(module):
    """Require direct calls through the imported subprocess module."""
    imports = [node for node in ast.walk(module) if (
        (isinstance(node, ast.ImportFrom) and node.module == "subprocess")
        or (isinstance(node, ast.Import) and any(n.name == "subprocess" for n in node.names)))]
    if len(imports) != 1 or ast.unparse(imports[0]) != "import subprocess":
        raise ValueError("review subprocess import")
    calls = {n for n in ast.walk(module) if isinstance(n, ast.Call) and same(n.func, "subprocess.run")}
    allowed = {n.func for n in calls}
    for node in ast.walk(module):
        if isinstance(node, ast.Attribute) and same(node.value, "subprocess"):
            if node not in allowed and node.attr not in {
                "PIPE", "DEVNULL", "TimeoutExpired", "SubprocessError", "CompletedProcess"
            }:
                raise ValueError("unreviewed subprocess operation")
    return calls


def profile(node, name):
    # Only invertible literal options and the two reviewed data expressions.
    if not isinstance(node, ast.Call) or len(node.args) != 1 or not same(node.func, "subprocess.run"):
        raise ValueError(f"review {name} subprocess")
    opts = {kw.arg: ast.unparse(kw.value) for kw in node.keywords}
    if len(opts) != len(node.keywords) or set(opts) - {
        "stdin", "input", "stdout", "stderr", "env", "close_fds", "pass_fds", "check", "timeout", "text"
    } or "stdin" in opts and "input" in opts:
        raise ValueError(f"review {name} options")
    expected = {"check": "False", "timeout": {"convert": "20", "verifyCall": "30"}.get(name, "10")}
    if name == "convert":
        expected["text"] = "True"
    if any(opts.get(k) != v for k, v in expected.items()) or ("text" in opts) != (name == "convert"):
        raise ValueError(f"review {name} controls")
    sinks = {"subprocess.PIPE": ".pipe", "subprocess.DEVNULL": ".discard", None: ".inherit"}
    try:
        env = {"{}": "false", None: "true"}[opts.get("env")]
        feed = {"subprocess.DEVNULL": ".discard", "verifier_input": ".pipe",
                None: ".inherit"}[opts.get("stdin", opts.get("input"))]
        out, err = (sinks[opts.get(key)] for key in ("stdout", "stderr"))
        close = {"True": "true", "False": "false"}[opts["close_fds"]]
        descriptors = {"tuple(descriptors)": "true", None: "false"}[opts.get("pass_fds")]
    except KeyError as exc:
        raise ValueError(f"unrecognized {name} channel") from exc
    if ("input" in opts) != (name == "verifyCall") or ("stdin" in opts and feed == ".pipe"):
        raise ValueError(f"review {name} input")
    return f"  | .{name} => ⟨{env}, {feed}, {out}, {err}, {close}, {descriptors}⟩"


def argv(node, variables):
    if not isinstance(node, ast.List):
        raise ValueError("expected signer argument list")
    args = []
    for arg in node.elts:
        if ast.unparse(arg) in variables:
            args.append(variables[ast.unparse(arg)])
        elif isinstance(arg, ast.Constant) and isinstance(arg.value, str) and arg.value.isascii() and arg.value.isprintable():
            args.append(json.dumps(arg.value))
        else:
            raise ValueError("unexpected value in signer arguments")
    return "[" + ", ".join(args) + "]"


def production(console):
    reader = function(console, "read_signer_config_secure")
    if not same(assigned(reader, "production"), 'environment == "production"'):
        raise ValueError("review signer environment")
    opening = reader.body[7]
    if not isinstance(opening, ast.Try) or len(opening.body) != 1:
        raise ValueError("review signer opening")
    branch = opening.body[0]
    if not isinstance(branch, ast.If) or not same(branch.test, "production"):
        raise ValueError("review production branch")
    selected = branch.body
    git = only((i for i, s in enumerate(selected) if same_target(s, "git")), "Git executable")
    prefix = selected[:git]
    # Pin path construction and the local comparison against the repository.
    if [ast.dump(stmt) for stmt in prefix] != [ast.dump(stmt) for stmt in ast.parse(PATH_SELECTION).body]:
        raise ValueError("review production path selection")
    branch = selected[git:]
    if (len(branch) != 10 or not same(branch[0].value, 'shutil.which("git")')
            or not rejects(branch[1]) or not same(branch[1].test, "not git")
            or not same_target(branch[8], "directory_fd") or not same(branch[8].value, "os.open(root, dir_flags)")):
        raise ValueError("review Git gate before signer open")
    results = {}
    for i, (name, var, cond) in enumerate([
        ("worktree", "repository_check", r'repository_check.returncode != 0 or repository_check.stdout != b"true\n"'),
        ("index", "tracked_check", 'tracked_check.returncode != 0 or tracked_check.stdout != b""'),
        ("ignore", "ignored_check", "ignored_check.returncode != 0"),
    ]):
        run, denied = branch[2 + 2*i:4 + 2*i]
        if not same_target(run, var) or not rejects(denied) or not same(denied.test, cond):
            raise ValueError(f"review {name} status gate")
        results[name] = run.value
    return results


def project(console_source, auth_source):
    console, auth = ast.parse(console_source), ast.parse(auth_source)
    cases = production(console)
    cases["convert"] = assigned(function(console, "derive_authority_from_public_key"), "completed")
    cases["verifyCall"] = assigned(function(console, "verify_local_call_intent"), "result")
    cases["openssl"] = only(launches(auth), "OpenSSL launcher")
    if launches(console) | launches(auth) != set(cases.values()):
        raise ValueError("unreviewed child process")
    if not same(cases["convert"].args[0], "command") or not same(cases["openssl"].args[0], "command"):
        raise ValueError("review signer command")
    lines = ["def policy : Site → Policy"]
    lines.extend(profile(run, name) for name, run in cases.items())
    variables = {"git": "tool", "str(root)": "root", "relative_label": "file"}
    for name in ("worktree", "index", "ignore", "verifyCall"):
        params = "tool root" if name == "worktree" else "tool root file"
        if name == "verifyCall":
            params = "tool config artifact"
            variables = {"executable": "tool", "str(signer.config_path)": "config", "str(artifact)": "artifact"}
        lines += ["", f"def {name}Args ({params} : String) :=", "  " + argv(cases[name].args[0], variables)]
    verify = assigned(function(auth, "verify_ed25519_signature_b64"), "verified")
    if (not isinstance(verify, ast.Call) or not same(verify.func, "_run_openssl_pkeyutl")
            or len(verify.args) != 2 or verify.keywords or not same(verify.args[1], "[public_der, message, signature]")):
        raise ValueError("review verifier descriptor order")
    args = ["tool", '"pkeyutl"']
    for arg in ast.literal_eval(verify.args[0]):
        if arg in ["/dev/fd/{fd0}", "/dev/fd/{fd1}", "/dev/fd/{fd2}"]:
            args.append('"/dev/fd/" ++ toString ' + ["pub", "msg", "sig"][int(arg[-2])])
        elif isinstance(arg, str) and arg.isascii() and arg.isprintable():
            args.append(json.dumps(arg))
        else:
            raise ValueError("review verifier command")
    lines += ["", "def verifyArgs (tool : String) (pub msg sig : Nat) :=",
              "  [" + ", ".join(args) + "]", "",
              "def repository (tree index ignore : Reply) : Bool :=",
              '  !(tree.code != 0 || tree.out != "true\\n".toUTF8.data.toList) &&',
              "  !(index.code != 0 || index.out != []) && !(ignore.code != 0)"]
    return "\n".join(lines)


PATH_SELECTION = """
root_input = repo_root.absolute()
root = repo_root.resolve()
absolute = resolved_path.absolute()
try:
    if os.path.commonpath([str(root_input), str(absolute)]) == str(root_input):
        relative = os.path.relpath(absolute, root_input)
    elif os.path.commonpath([str(root), str(absolute)]) == str(root):
        relative = os.path.relpath(absolute, root)
    else:
        raise ValueError
except ValueError as exc:
    raise ValueError("production signer config must be inside the repository") from exc
components = Path(relative).parts
if not components or any(component in {"", ".", ".."} for component in components):
    raise ValueError("production signer config path is invalid")
relative_label = os.path.join(*components)
"""

DEFS = "Site Channel Policy Reply Parent Descriptors Child launch Step trace git gitOK production verifier args stageChild Matches Ready Log Realized Exposed Pair Public visible summary Possible"
CLAIMS = "channels independent history git_commands repository_iff git_iff custody converter verifier_exact verifier_iff guarded prepared no_partial staging inputs_exact pair submitted summary_eq possible_iff traces detached"
REVIEWED = "33508994bcf94c1d2c44de52e605f12b4e50e9371de01cad59da880106245ab1"


def check(console: str, auth: str, model: str) -> None:
    source = project(console, auth)
    if model.count("namespace Source") != 1 or "\n" + source + "\n" not in model:
        raise ValueError("review signer subprocess projection")
    reviewed = definitions(model, DEFS) + "\n" + statements(model, CLAIMS)
    if sha256(reviewed.encode()).hexdigest() != REVIEWED:
        raise ValueError("review signer subprocess semantics and guarantees")


if __name__ == "__main__":
    check(CONSOLE.read_text(), AUTH.read_text(), MODEL.read_text())
    print("Checked environment, streams and descriptor selection for six signer process launch sites.")
