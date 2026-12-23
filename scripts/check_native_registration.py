#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check native registration words and selected source paths from SALE to the IVM host.

The reviewed fragments cover the register mapping and mint budget transitions.
They assume faithful compiler, runtime and execution outside those fragments.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from check_exact_pips import ROOT, functions, single
from check_native_quantities import definitions

REVIEWED = {
    "sale": "af9f83bbe63af1f835b25d53e086009eda32bc08cc0d2f5f1db669bff2423b77",
    "registration": "4019304e404866e26eaf47e33a051179910ba1cb00531fbe4d976e188d4b9217",
    "model": "ed5aa9580c988d8efe412af8c198f653d49415ea6a3b1f9fbb81b3d0b504ece2",
    "numeric": "e9365647f47a780ca0daca09fb64fca77bcf896291e589ac53cfc998312cc282",
    "words": "1c4845d4f18badead69949c11319db0e6780a9fe46e5ea9e32a91910c2809065",
    "tokens": "dffe86bfbd437849c1f3da8b3adbbb3dcf343b79857cfdfd8bd8d555ce57956a",
    "cache": "2ed0b8a68f0504422ba034cab163e60e9ec4d2a4a0e90f46d031efa16a059b08",
    "surface": "3f4c44047035edc9e282c638ea1d808ca89b9a73da058f8018ad4f98f2df68f3",
    "semantic": "e38ee2d10a4d7ca77b45c9208c59b37d4ca11564b380bde26dca91adab511be9",
    "lowering": "b71b9aa93277c69af0f069755b7b06297ee0fe9f2f4ebe5895caae2b202679d1",
    "emission": "99bd9959ddbd5fb87ccef36b1987c35295509129cb5428bd5d369a12ffda6357",
    "verifier": "d93f75f5d881ec5ef45d3a3bde2c22d380962b0be80afc0807cb587b5aed8123",
    "host": "f1f4e9c66393667c5eaa014a3365eb48eb20eba8dab887a027aac24ec56fce19",
}


def sources(iroha: Path) -> dict[str, str]:
    lean = iroha / "formal/lean/Iroha"
    crates = iroha / "crates"
    lang = crates / "kotodama_lang/src"
    core = crates / "iroha_core/src"
    return {
        "sale": (ROOT / "contracts/launchpad/sale_factory.ko").read_text(),
        "registration": (ROOT / "formal/NativeRegistration.lean").read_text(),
        "model": (lean / "Core/Numeric.lean").read_text(),
        "guards": (lean / "Isi/Asset/NumericGuards.lean").read_text(),
        "cache": (lean / "Isi/Asset/MintCache.lean").read_text(),
        "definition": (crates / "iroha_data_model/src/asset/definition.rs").read_text(),
        "numeric": (crates / "iroha_primitives/src/numeric.rs").read_text(),
        "surface": (crates / "kotodama_surface/src/builtins.rs").read_text(),
        "semantic": (lang / "semantic.rs").read_text(),
        "ir": (lang / "ir.rs").read_text(),
        "compiler": (lang / "compiler.rs").read_text(),
        "isa": (lang / "compiler/isa.rs").read_text(),
        "abi": (crates / "ivm_abi/src/syscalls.rs").read_text(),
        "verifier": (lang / "verify/bytecode/syscalls.rs").read_text(),
        "host": (core / "smartcontracts/ivm/host.rs").read_text(),
        "asset": (core / "smartcontracts/isi/asset.rs").read_text(),
        "state": (core / "state.rs").read_text(),
    }


def reviewed(s: dict[str, str]) -> dict[str, str]:
    asset = s["definition"]
    surface = s["surface"]
    semantic = s["semantic"]
    return {
        "sale": single(s["sale"], r"^        ledger::asset::register\(.*?^        \);\n"
                                  r"        ledger::asset::mint\(.*?^        \);$"),
        "registration": definitions(s["registration"], "specWord readSpec scaleValid mintWord valid readMint"),
        "model": "\n".join([
            definitions(s["model"], "maxScale NumericSpec"),
            definitions(s["guards"], "Mintability consume remaining"),
            definitions(s["cache"], "remember promote fromMap read store checkMint Coherent"),
        ]),
        "numeric": "\n".join([
            single(s["numeric"], r"^pub const MAX_DECIMAL_SCALE: [^\n]+;$"),
            single(s["numeric"], r"^pub struct NumericSpec \{.*?^\}$"),
            single(s["numeric"], r"^impl NumericSpec \{.*?^\}$"),
        ]),
        "words": "\n".join([
            single(asset, r"^pub const MAX_ASSET_NAME_LEN: [^\n]+;$"),
            *functions(asset, "validate_asset_name"),
            single(asset, r"^pub mod ivm_registration \{.*?(?=^    #\[cfg\(test\)\])"),
            single(asset, r"^    pub enum AssetBalancePolicy \{.*?^    \}$"),
            single(asset, r"^    pub struct AssetDefinition \{.*?^    \}$"),
            single(asset, r"^impl AssetDefinition \{.*?^    pub fn new\(.*?^    \}$"),
        ]),
        "tokens": "\n".join([
            single(asset, r"^    pub enum Mintable \{.*?^    \}$"),
            single(asset, r"^    pub struct MintabilityTokens \{.*?^    \}$"),
            *(single(asset, rf"^    impl {kind} \{{.*?^    \}}$")
              for kind in ("MintabilityTokens", "From<MintabilityTokens> for u32", "Mintable")),
            *functions(asset, "consume_mintability", methods=True),
        ]),
        "cache": "\n".join([
            *functions(s["state"], "mintable_for", methods=True),
            *functions(s["asset"], "assert_can_mint_cached", methods=True),
            single(s["asset"], r"^    impl Execute for Mint<Quantity, Asset> \{.*?^    \}$"),
        ]),
        "surface": "\n".join([
            single(surface, r'^            Self::RegisterAsset => "ledger::asset::[^\n]+$'),
            single(surface, r'^            Self::NumericSpecUnconstrained => "NumericSpec::.*?'
                            r'^            Self::MintableLimited => "[^\n]+$'),
            single(surface, r"^            Self::RegisterAsset => &\[s::[^\n]+$"),
            single(surface, r"^            Self::RegisterAsset => S::new\(.*?^            \),$"),
            single(surface, r"^            Self::RegisterAsset => signature.with_names\(.*?^            \]\),$"),
            single(surface, r"^            Self::NumericSpecUnconstrained \| Self::NumericSpecInteger => S::.*?"
                            r"^            Self::MintableLimited => S::[^\n]+$"),
            single(surface, r"^            Self::NumericSpecFractional => signature.with_names.*?"
                            r"^            Self::MintableLimited => signature.with_names[^\n]+$"),
            single(surface, r"^    pub const fn is_compile_time_nominal\(.*?^    \}$"),
            *functions(surface, "from_source_name nominal_value", methods=True),
        ]),
        "semantic": "\n".join([
            *functions(semantic, "analyze_register_asset_call analyze_builtin_literal_argument nominal_argument_word"),
            single(semantic, r"^                if let Some\(builtin\) = source_builtin\n"
                             r"                    && let Some\(typed\) =\n"
                             r"                        analyze_builtin_literal_argument\(.*?^                \}$"),
            single(semantic, r"^        Builtin::RegisterAsset => [^\n]+$"),
        ]),
        "lowering": "\n".join([
            *functions(s["ir"], "lower_expr_as_u64"),
            single(s["ir"], r"^        Builtin::RegisterAsset => \{.*?^        \}$"),
            single(s["compiler"], r"^                        Instr::RegisterAsset \{.*?^                        \}$"),
            single(s["abi"], r"^pub const SYSCALL_REGISTER_ASSET: [^\n]+;$"),
        ]),
        # Registration now uses the fixed C10 encoder. Pin the register
        # copies and syscall emission through their wide ISA bindings.
        "emission": "\n".join([
            single(s["compiler"], r"^mod isa;$"),
            *functions(s["compiler"], "push_word push_syscall"),
            single(s["isa"], r"^pub\(super\) use c10_encoding::\{.*?^\};$"),
            single(s["isa"], r"^use ivm_abi::\{[^\n]+;$"),
            *(single(s["isa"], rf"^pub\(super\) fn {name}\(.*?^\}}$") for name in ("fit_imm", "encode_addi")),
        ]),
        "verifier": single(s["verifier"], r"^            syscalls::SYSCALL_REGISTER_ASSET => \{.*?^            \}$"),
        "host": single(s["host"], r"^                ivm::syscalls::SYSCALL_REGISTER_ASSET => \{"
                                  r".*?^                \}$"),
    }


def check(src: dict[str, str]) -> None:
    current = reviewed(src)
    if current.keys() != REVIEWED.keys():
        raise ValueError("missing native registration source group")
    for name, body in current.items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against native registration proofs")


# Emit scale, exact re-encoding, remaining calls and the result of one use.
# A dash means decoding failed. An asterisk denotes no finite limit.
LEAN = r"""
open SoraSwap.NativeRegistration
open Iroha.Isi.Asset.Numeric (Mintability consume remaining)

private def showLimit : Option Nat → String
  | none => "*"
  | some n => toString n

private def showBudget (m : Mintability) := s!"{mintWord m}/{showLimit (remaining m)}"

#eval show IO Unit from do
  for w in (WORDS : List Nat) do
    let spec := match readSpec w with
      | none => "-"
      | some s => s!"{specWord s}/{showLimit s.scale}"
    let mode := match readMint w with
      | none => "-"
      | some m =>
        let next := match consume m with
          | .error _ => "refused"
          | .ok value => showBudget value
        s!"{showBudget m}>{next}"
    IO.println s!"registration {w} {spec} {mode}"
"""

RUST = r"""
use iroha_data_model::asset::definition::{ivm_registration::*, Mintable};

fn budget(m: Mintable) -> String {
    let left = match m {
        Mintable::Infinitely => "*".to_owned(),
        Mintable::Once => "1".to_owned(),
        Mintable::Not => "0".to_owned(),
        Mintable::Limited(tokens) => tokens.value().to_string(),
    };
    format!("{}/{left}", mintable_word(m))
}

fn main() {
    let sale = decode_registration(b"SALE", 29, 1).unwrap();
    assert_eq!(sale.name, "SALE");
    assert_eq!(sale.spec.scale(), Some(28));
    assert_eq!(sale.mintable, Mintable::Once);
    assert!(decode_registration(b"", 29, 1).is_err());
    assert!(Mintable::limited_from_u32(0).is_err());
    for arg in std::env::args().skip(1) {
        let w: u64 = arg.parse().unwrap();
        let spec = numeric_spec_from_word(w).ok();
        let mode = mintable_from_word(w).ok();
        assert_eq!(decode_registration(b"SALE", w, 1).ok().map(|r| r.spec), spec);
        assert_eq!(decode_registration(b"SALE", 29, w).ok().map(|r| r.mintable), mode);
        let spec = spec.map_or("-".to_owned(), |s| {
            assert_eq!(numeric_spec_word(s), w);
            let scale = s.scale().map_or("*".to_owned(), |n| n.to_string());
            format!("{w}/{scale}")
        });
        let mode = mode.map_or("-".to_owned(), |mut m| {
            assert_eq!(mintable_word(m), w);
            let before = budget(m);
            let next = match m.consume_one() {
                Err(_) => {
                    assert_eq!(m, Mintable::Not);
                    "refused".to_owned()
                }
                Ok(flipped) => {
                    assert_eq!(flipped, m == Mintable::Not);
                    assert_eq!(mintable_from_word(mintable_word(m)).unwrap(), m);
                    budget(m)
                }
            };
            format!("{before}>{next}")
        });
        println!("registration {w} {spec} {mode}");
    }
}
"""


def words() -> list[int]:
    """All valid scale words and all tags near the 32-bit and 64-bit boundaries."""
    values = set(range(128))
    for boundary in (2**31, 2**32, 2**62):
        for payload in range(boundary - 2, boundary + 2):
            values.update((payload << 2) | tag for tag in range(4))
    values.update((2**32 - 1, 2**32, 2**32 + 1))
    return sorted(w for w in values if w < 2**64)


def compare(inputs: list[int], lean: list[str], rust: list[str]) -> None:
    if len(lean) != len(inputs) or len(rust) != len(inputs):
        raise ValueError("unexpected native registration probe length")
    for w, wanted, actual in zip(inputs, lean, rust):
        if not wanted.startswith(f"registration {w} ") or wanted != actual:
            raise ValueError(f"word {w} differs between Lean ({wanted}) and Rust ({actual})")


def probe(iroha: Path, data_model: Path, model: str) -> None:
    """Run the Lean projection and a local Rust probe linked to the selected rlib."""
    cases = words()
    script = model + "\n" + LEAN.replace("WORDS", str(cases))
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"], cwd=iroha / "formal/lean",
        text=True, input=script, stdout=subprocess.PIPE,
    )
    if result.returncode:
        raise ValueError(f"Lean registration probe failed\n{result.stdout}")
    lean = [row for row in result.stdout.splitlines() if row.startswith("registration ")]
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "native_registration"
        subprocess.run(["rustc", "--edition=2024", "--crate-name", "native_registration",
                        "-L", f"dependency={data_model.parent}",
                        "--extern", f"iroha_data_model={data_model}", "-", "-o", str(exe)],
                       cwd=iroha, text=True, input=RUST, check=True)
        rust = subprocess.check_output([str(exe), *map(str, cases)], text=True).splitlines()
    compare(cases, lean, rust)
    print(f"Lean and Rust agree on {len(cases)} registration words, round trips and mint consumption")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--data-model", type=Path, help="path to the selected libiroha_data_model rlib")
    args = parser.parse_args()
    src = sources(args.iroha)
    check(src)
    print("Checked registration words, mint budget, SALE arguments and REGISTER_ASSET dispatch")
    if args.data_model:
        probe(args.iroha, args.data_model.resolve(strict=True), src["registration"])
