#!/usr/bin/env python3
"""Closed source gate for the two Ed25519 result paths, without loading any keys.

Check the exact AST, including exceptions and all returns. Reuse the private
descriptor and call-site gates. Base64 and subprocess semantics remain trusted.
"""
import ast
import itertools
import json
import re

from check_privacy import ROOT, assigned, check_signing, function, signing_command

AUTH = ROOT / "scripts/iroha_canonical_request_auth.py"
CONSOLE = ROOT / "scripts/serve_contract_console.py"
MODEL = ROOT / "formal/SoraSwap/SigningResult.lean"
BOUNDARY = ROOT / "formal/SoraSwap/SigningBoundary.lean"
KEYS = ROOT / "formal/SoraSwap/SigningKeys.lean"
ACCESS = ROOT / "formal/SoraSwap/AccessLog.lean"


def projection(auth, console, boundary):
    module = ast.parse(auth)
    signing_command(module)
    check_signing(ast.parse(console), module)
    # Bind the actual wrapper and the two reviewed context arguments.
    signer = function(module, "sign_ed25519_message")
    verify = function(module, "verify_ed25519_signature_b64")
    names = {"ED25519_PRIVATE_MULTIHASH_RE", "ED25519_PUBLIC_MULTIHASH_RE"}
    patterns = [n for n in module.body if isinstance(n, ast.Assign) and any(
        isinstance(t, ast.Name) and t.id in names for t in n.targets)]
    reviewed = ast.parse(r'''
ED25519_PRIVATE_MULTIHASH_RE = re.compile(r"^802620([0-9A-Fa-f]{64})$")
ED25519_PUBLIC_MULTIHASH_RE = re.compile(r"^ed0120([0-9A-Fa-f]{64})$", re.IGNORECASE)

def raw_ed25519_public_key_hex(public_key: str | None) -> str:
    public_match = ED25519_PUBLIC_MULTIHASH_RE.fullmatch(public_key or "")
    if public_match is None:
        raise ValueError("Ed25519 signing requires a canonical public key")
    return public_match.group(1).lower()


def verify_ed25519_signature_b64(
    public_key: str | None,
    message: bytes,
    signature_b64: str,
) -> bool:
    try:
        signature = base64.b64decode(signature_b64, validate=True)
    except (ValueError, TypeError):
        return False
    if len(signature) != 64 or base64.b64encode(signature).decode("ascii") != signature_b64:
        return False
    public_der = bytes.fromhex("302a300506032b6570032100") + bytes.fromhex(
        raw_ed25519_public_key_hex(public_key)
    )
    try:
        verified = _run_openssl_pkeyutl(
            [
                "-verify",
                "-rawin",
                "-pubin",
                "-inkey",
                "/dev/fd/{fd0}",
                "-keyform",
                "DER",
                "-in",
                "/dev/fd/{fd1}",
                "-sigfile",
                "/dev/fd/{fd2}",
            ],
            [public_der, message, signature],
        )
    except OSError:
        # Descriptor setup and teardown errors can include local paths.
        raise ValueError("local Ed25519 signing failed to execute") from None
    return verified.returncode == 0


def sign_ed25519_message(
    private_key: str,
    public_key: str | None,
    message: bytes,
    *,
    context: str,
) -> str:
    private_match = ED25519_PRIVATE_MULTIHASH_RE.fullmatch(private_key)
    if private_match is None:
        raise ValueError(f"{context} requires a canonical Ed25519 private key")
    private_der = bytes.fromhex("302e020100300506032b657004220420") + bytes.fromhex(
        private_match.group(1)
    )
    try:
        signed = _run_openssl_pkeyutl(
            ["-sign", "-rawin", "-inkey", "/dev/fd/{fd0}", "-keyform", "DER", "-in", "/dev/fd/{fd1}"],
            [private_der, message],
        )
    except OSError:
        raise ValueError("local Ed25519 signing failed to execute") from None
    if signed.returncode != 0 or len(signed.stdout) != 64:
        raise ValueError(f"local {context} failed")
    signature_b64 = base64.b64encode(signed.stdout).decode("ascii")
    if not verify_ed25519_signature_b64(public_key, message, signature_b64):
        raise ValueError("configured Ed25519 public and private keys do not form a signing pair")
    return signature_b64
''').body
    actual = [*patterns, function(module, "raw_ed25519_public_key_hex"), verify, signer]
    if list(map(ast.dump, actual)) != list(map(ast.dump, reviewed)):
        raise ValueError("review signing and verification outputs, input order and diagnostic exits")

    # Extract the public key envelope and check that the private key envelope
    # uses precisely the existing SigningBoundary projection.
    def envelope(node):
        der, = [n for n in ast.walk(node) if isinstance(n, ast.Call)
                and ast.unparse(n.func) == "bytes.fromhex" and isinstance(n.args[0], ast.Constant)]
        return list(bytes.fromhex(ast.literal_eval(der.args[0])))

    match = re.findall(r"def der \(seed : Seed\) : Bytes :=\s*(\[[^]]+\]) \+\+ seed.val", boundary)
    if len(match) != 1 or ast.literal_eval(match[0]) != envelope(signer):
        raise ValueError("review SigningBoundary.der")
    return f"""namespace Projection

structure Codec where
  encode : Bytes → String
  decode : String → Option Bytes

inductive Child where
  | missing
  | failure (detail : String)
  | exited (code : Int) (stdout stderr : Bytes)

abbrev RunTool := List Bytes → Child

def publicDer (key : Seed) : Bytes :=
  {envelope(verify)} ++ key.val

def missing := "local Ed25519 signing requires the openssl executable"
def failed := "local Ed25519 signing failed to execute"
def invalidPublic := "Ed25519 signing requires a canonical public key"
def unmatched := "configured Ed25519 public and private keys do not form a signing pair"

def signReply (ctx : String) : Child → Except String Bytes
  | .missing => .error missing
  | .failure _ => .error failed
  | .exited code out _ =>
    if code ≠ 0 ∨ out.length ≠ 64 then .error ("local " ++ ctx ++ " failed") else .ok out

def verifyReply : Child → Except String Bool
  | .missing => .error missing
  | .failure _ => .error failed
  | .exited code _ _ => .ok (code == 0)

def verify (c : Codec) (run : RunTool) (publicKey : Option Seed)
    (msg : Bytes) (text : String) : Except String Bool :=
  match c.decode text with
  | none => .ok false
  | some raw =>
    if raw.length ≠ 64 ∨ c.encode raw ≠ text then .ok false else
    match publicKey with
    | none => .error invalidPublic
    | some key => verifyReply (run [publicDer key, msg, raw])

def sign (c : Codec) (run : RunTool) (ctx : String) (privateKey publicKey : Option Seed)
    (msg : Bytes) : Except String String :=
  match privateKey with
  | none => .error (ctx ++ " requires a canonical Ed25519 private key")
  | some key =>
    match signReply ctx (run [der key, msg]) with
    | .error err => .error err
    | .ok raw =>
      let text := c.encode raw
      match verify c run publicKey msg text with
      | .error err => .error err
      | .ok false => .error unmatched
      | .ok true => .ok text

end Projection"""


def key_projection(auth, access):
    # The complete signer and verifier ASTs above fix fullmatch, group(1),
    # public lowercasing, fromhex and the two different argument lists.
    module = ast.parse(auth)

    def prefixes(role):
        name = f"ED25519_{role}_MULTIHASH_RE"
        writes = [n for n in ast.walk(module) if isinstance(n, ast.Name)
                  and isinstance(n.ctx, (ast.Store, ast.Del)) and n.id == name]
        if len(writes) != 1:
            raise ValueError(f"review assignments to {name}")
        call = assigned(module, name)
        pattern = ast.literal_eval(call.args[0])
        shape = re.fullmatch(r"\^([0-9a-f]{6})\(\[0-9A-Fa-f\]\{([0-9]+)\}\)\$", pattern)
        if not shape:
            raise ValueError(f"review {name} format")
        tag, size = shape.groups()
        choices = [sorted({c.upper(), c}) if len(call.args) == 2 else [c] for c in tag]
        return ["".join(cs) for cs in itertools.product(*choices)], int(size)

    private, digits = prefixes("PRIVATE")
    public, public_digits = prefixes("PUBLIC")
    if digits != public_digits or digits != 64:
        raise ValueError("review Ed25519 key size")
    shared = """def hex (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none"""
    if access.count("\n" + shared + "\n") != 1:
        raise ValueError("review the shared hex digit decoder")
    return f"""open AccessLog.Projection (hex)

namespace Projection

inductive Role where
  | secret | verification

def tags : Role → List String
  | .secret => {json.dumps(private)}
  | .verification => {json.dumps(public)}

def decode : List Char → Option Bytes
  | [] => some []
  | [_] => none
  | a :: b :: rest => do
    let hi ← hex a
    let lo ← hex b
    let more ← decode rest
    return (16 * hi + lo).toUInt8 :: more

def payload : Role → List Char → List Char
  | .secret, xs => xs
  | .verification, xs => xs.map Char.toLower

def parse (r : Role) (s : String) : Option Seed :=
  let xs := s.toList.drop {len(private[0])}
  if String.ofList (s.toList.take {len(private[0])}) ∈ tags r ∧ xs.length = {digits} then do
    let bytes ← decode (payload r xs)
    if h : bytes.length = {digits // 2} then some ⟨bytes, h⟩ else none
  else none

def sign (codec : SigningResult.Projection.Codec) (run : SigningResult.Projection.RunTool)
    (ctx secret : String) (pub : Option String) (msg : Bytes) :=
  SigningResult.Projection.sign codec run ctx
    (parse .secret secret) (parse .verification (pub.getD "")) msg

end Projection"""


def check(auth, console, model, boundary, keys=None, access=None):
    expected = projection(auth, console, boundary)
    if (model.count("namespace Projection") != 1 or model.count("end Projection") != 1
            or "\n" + expected + "\n" not in model):
        raise ValueError("review SoraSwap.SigningResult")
    keys = KEYS.read_text() if keys is None else keys
    expected_keys = key_projection(auth, ACCESS.read_text() if access is None else access)
    if (keys.count("namespace Projection") != 1 or keys.count("end Projection") != 1
            or "\n" + expected_keys + "\n" not in keys):
        raise ValueError("review SoraSwap.SigningKeys")


if __name__ == "__main__":
    check(AUTH.read_text(), CONSOLE.read_text(), MODEL.read_text(), BOUNDARY.read_text())
    print("Checked Ed25519 key parsing, signing and verification result gates and fixed diagnostics.")
