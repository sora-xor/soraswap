// SPDX-License-Identifier: Apache-2.0
//! Generate public state vectors for formal/SoraSwap/StateExamples.lean.
//! This uses the compiler, VM and native proof API. No RPC, live state or keys.
//! Run from the SoraSwap root in Bash with a single coherent set of local
//! Iroha debug rlibs (for example from the focused iroha_core host tests).
//!
//! ```bash
//! set -eu
//! deps=../iroha/target/debug/deps
//! mkdir -p tmp
//! work=$(mktemp -d "$PWD/tmp/state-vectors.XXXXXXXX")
//! flags=()
//! for crate in hex iroha_allocation iroha_crypto iroha_data_model iroha_model_base iroha_primitives ivm ivm_abi kotodama_lang norito; do
//!   libs=("$deps"/lib"$crate"-*.rlib)
//!   test "${#libs[@]}" = 1 && test -f "${libs[0]}" || exit 1
//!   flags+=(--extern "$crate=${libs[0]}")
//! done
//! compiler=$(cd ../iroha && rustup which rustc)
//! "$compiler" --edition 2024 -L "dependency=$deps" "${flags[@]}" scripts/state_point_vectors.rs -o "$work/generate"
//! "$work/generate"
//! ```
//!
//! With --layout the arguments are owner=artifact pairs from state_layout.py.
//! The default mode prints key=value rows. Bytes use lowercase hex, counts and bit
//! indices are decimal. Paths are UTF-8 strings and also emitted as hex.

use iroha_allocation::AllocationBudget;
use iroha_crypto::Hash;
use iroha_data_model::contract_state_proof::{
    ContractStateMapV1, contract_state_key_hash_v1, contract_state_value_hash_v1,
    decode_verified_contract_state_value_inclusion_proof_v1,
};
use iroha_model_base::state_path::StatePath;
use iroha_primitives::{bigint::BigInt, numeric::Quantity};
use ivm::{CoreHost, IVM, IvmProfileId, PreparedContract};
use ivm_abi::{
    metadata::EmbeddedStateType as Ty,
    numeric_tlv::{encode_int, encode_quantity},
    state_value::{
        StateValueAtomV1, StateValueRecordV1, decode_canonical_state_value_record_v1,
        state_value_schema_for_embedded_type_v1, state_value_schema_hash_v1,
    },
};
use kotodama_lang::compiler::{Compiler, CompilerMode, CompilerOptions};

const OWNER: &str = "cover.policy_manager";
const FIELD: &str = "CoverPolicyPayoutAmount";

fn compile(source: &str) -> PreparedContract {
    let bytes = Compiler::new_with_options(CompilerOptions {
        mode: CompilerMode::Production,
        ..CompilerOptions::default()
    })
    .compile_source(source)
    .expect("compile synthetic fixture");
    let profile = IvmProfileId::declared(&bytes).expect("declared IVM profile");
    ivm::prepare_contract_for_profile(bytes.into(), profile).expect("prepare compiled program")
}

fn map_types<'a>(contract: &'a PreparedContract, field: &str) -> (&'a Ty, &'a Ty) {
    let declaration = contract
        .contract_interface()
        .states
        .iter()
        .find(|s| s.name == field)
        .expect("map declaration");
    let Ty::StateMap { key, value } = &declaration.ty else {
        panic!("expected StateMap")
    };
    (key, value)
}

fn schema_bytes(ty: &Ty) -> Vec<u8> {
    let schema = state_value_schema_for_embedded_type_v1(ty).expect("persistable CNTR type");
    norito::encode_canonical(&schema).expect("KSV1 frame")
}

fn emit_schema(name: &str, ty: &Ty) -> [u8; 32] {
    let encoded = schema_bytes(ty);
    let digest = state_value_schema_hash_v1(&encoded);
    println!("{name}.schema={}", hex::encode(encoded));
    println!("{name}.hash={}", hex::encode(digest));
    digest
}

fn record(schema_hash: [u8; 32], envelope: Vec<u8>) -> Vec<u8> {
    let value = StateValueRecordV1 {
        schema_hash,
        atoms: vec![StateValueAtomV1::Pointer(envelope)],
    };
    let bytes = norito::encode_canonical(&value).expect("KRV1 frame");
    assert_eq!(
        decode_canonical_state_value_record_v1(&bytes).unwrap(),
        value
    );
    bytes
}

fn opening(name: &str, map: &ContractStateMapV1, path: &StatePath, value: &[u8]) {
    let proof = map.proof(path, value).expect("membership");
    assert!(proof.verify(path, map.root()));
    let wire = norito::encode_canonical(&proof).expect("canonical proof");
    let decoded = decode_verified_contract_state_value_inclusion_proof_v1(&wire, path, map.root())
        .expect("native proof verification");
    assert_eq!(decoded, proof);
    assert!(!proof.verify(&"different/path".parse().unwrap(), map.root()));
    let mut modified = proof.clone();
    modified.value.push(0);
    assert!(!modified.verify(path, map.root()));

    println!("{name}.path={path}");
    println!("{name}.path_hex={}", hex::encode(path.as_ref().as_bytes()));
    println!("{name}.value={}", hex::encode(value));
    println!("{name}.key_hash={}", contract_state_key_hash_v1(path));
    println!("{name}.value_hash={}", contract_state_value_hash_v1(value));
    println!("{name}.root={}", map.root());
    println!("{name}.version={}", proof.version);
    println!("{name}.count={}", proof.leaf_count);
    println!("{name}.steps={}", proof.steps.len());
    for (i, step) in proof.steps.iter().enumerate() {
        println!("{name}.{i}.bit={}", step.bit);
        println!("{name}.{i}.prefix={}", hex::encode(step.prefix));
        println!("{name}.{i}.sibling={}", step.sibling);
    }
    println!("{name}.proof={}", hex::encode(wire));
}

fn declaration<'a>(source: &'a str, field: &str) -> &'a str {
    let suffix = format!(" {field};");
    source
        .lines()
        .map(str::trim)
        .find(|line| line.starts_with("state StateMap<") && line.ends_with(&suffix))
        .expect("map from checked-in source")
}

fn layout(arg: &str) {
    let (owner, path) = arg.split_once('=').expect("owner=artifact");
    let bytes = std::fs::read(path).expect("read compiled artifact");
    let profile = IvmProfileId::declared(&bytes).expect("declared IVM profile");
    let program =
        ivm::prepare_contract_for_profile(bytes.into(), profile).expect("prepare artifact");
    let hash = |ty: &Ty| hex::encode(state_value_schema_hash_v1(&schema_bytes(ty)));
    for field in &program.contract_interface().states {
        let (key, value) = match &field.ty {
            Ty::StateMap { key, value } if matches!(**key, Ty::Bytes) => {
                assert!(matches!(**value, Ty::AssetDefinitionId));
                ("bytes".into(), "asset".into())
            }
            Ty::StateMap { key, value } => (hash(key), hash(value)),
            Ty::Bytes => ("-".into(), "bytes".into()),
            ty => ("-".into(), hash(ty)),
        };
        println!("{owner} {} {key} {value}", field.name);
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    if let Some(mode) = args.next() {
        assert_eq!(mode, "--layout");
        for arg in args {
            layout(&arg);
        }
        return;
    }

    // Compile only the relevant declarations. The synthetic entrypoint stores
    // 17 full units, without entering the deployed insurance workflow.
    let source = include_str!("../contracts/cover/policy_manager.ko");
    let contract = compile(&format!(
        "seiyaku PolicyManager {{ {}
           kotoage fn write() authorize(anyone) {{
             let quantity amount = 17;
             {FIELD}[5] = amount;
           }}
         }}",
        declaration(source, FIELD)
    ));
    let (key_ty, value_ty) = map_types(&contract, FIELD);
    assert_eq!((key_ty, value_ty), (&Ty::Int, &Ty::Quantity));
    let key = record(
        emit_schema("int", key_ty),
        encode_int(&BigInt::from_i128(5)).unwrap(),
    );
    let value = record(
        emit_schema("quantity", value_ty),
        encode_quantity(&Quantity::from(17_u32)).unwrap(),
    );
    let logical = ivm::host::canonical_state_map_path(&FIELD.parse().unwrap(), &key).unwrap();
    let mut vm = IVM::try_new(1_000_000).unwrap();
    vm.load_prepared(&contract).unwrap();
    vm.set_register(1, vm.memory.code_len());
    let pc =
        contract.instruction_entry_pc() + contract.entrypoint_descriptor("write").unwrap().entry_pc;
    vm.set_program_counter(pc).unwrap();
    let mut host = CoreHost::new();
    vm.run_with_host(&mut host)
        .expect("execute synthetic write");
    assert_eq!(host.state_paths(), [logical.to_string()]);
    assert_eq!(
        host.state_bytes(logical.as_ref()).as_deref(),
        Some(value.as_slice())
    );

    // The standalone VM exposes the logical path. Apply iroha_core's deployed
    // scope rule to the synthetic address, which deliberately equals OWNER.
    let scope = hex::encode(Hash::new(OWNER.as_bytes()).as_ref());
    let physical: StatePath = format!("sc/{scope}/{logical}").parse().unwrap();
    println!("cover.owner={OWNER}");
    println!("cover.address={OWNER}");
    println!("cover.scope={scope}");
    println!("cover.key={}", hex::encode(&key));
    println!("cover.logical={logical}");
    let budget = AllocationBudget::new(1 << 20);
    let singleton = ContractStateMapV1::capture([(&physical, value.as_slice())], &budget).unwrap();
    opening("cover", &singleton, &physical, &value);

    let pool = include_str!("../contracts/dlmm/dlmm_pool.ko");
    let (_, body) = pool.split_once("struct Position {").unwrap();
    let (fields, _) = body.split_once('}').unwrap();
    let dlmm = compile(&format!(
        "seiyaku DlmmPool {{ struct Position {{{fields}}} {} {}
           view fn main() authorize(anyone) -> int {{ return 0; }}
         }}",
        declaration(pool, "Positions"),
        declaration(pool, "BinFeePotBase")
    ));
    emit_schema("position", map_types(&dlmm, "Positions").1);
    emit_schema("pot", map_types(&dlmm, "BinFeePotBase").1);

    let alpha: StatePath = "sc/alpha/Balance".parse().unwrap();
    let beta: StatePath = "sc/beta/Balance".parse().unwrap();
    let pair = ContractStateMapV1::capture(
        [(&alpha, b"one".as_slice()), (&beta, b"two".as_slice())],
        &budget,
    )
    .unwrap();
    opening("alpha", &pair, &alpha, b"one");
    opening("beta", &pair, &beta, b"two");
}
