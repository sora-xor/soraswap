// SPDX-License-Identifier: Apache-2.0
//! Export public, unsigned C10 compiler images as native publication test vectors.
//! Usage: c10_publication_vectors NEW_DIRECTORY [ROOT/]artifacts/compiled/MODULE/NAME.to ...
//! For each image write MODULE.NAME.norito and MODULE.NAME/FIELD.raw. The latter
//! retain option tags and nested lengths, excluding just the outer field length.
//! No sidecar, network, credentials or signing operation is involved.
//!
//! Build with the Iroha checkout's rustc and three matching debug rlibs.
//! From the SoraSwap root in Bash, set `model`, `admission`, and `norito` to
//! the respective full rlib paths in `$deps` from a single Iroha build.
//!
//! ```bash
//! deps="$PWD/../iroha/target/debug/deps"
//! work=$(mktemp -d "$PWD/tmp/c10-publication.XXXXXXXX")
//! compiler=$(cd ../iroha && rustup which rustc)
//! "$compiler" --edition 2024 -C debuginfo=0 -C strip=symbols -L "dependency=$deps" \
//!   --extern "iroha_data_model=$model" --extern "ivm_artifact_admission=$admission" \
//!   --extern "norito=$norito" scripts/c10_publication_vectors.rs -o "$work/export"
//! "$work/export" "$work/frames" artifacts/compiled/*/*.to
//! ```

use iroha_data_model::ivm_c10::ContractManifestC10V1;
use ivm_artifact_admission::verify_contract_artifact;
use norito::core::{self, Compression, DecodeBudgetContext, DecodeFlagsGuard, Header};
use std::{
    collections::BTreeMap,
    env,
    error::Error,
    fs::{self, File},
    io::Write,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

// Local fixture export budget, independent of any deployed network's limits.
const LIMIT: usize = 16 * 1024 * 1024;

struct Vector {
    frame: Vec<u8>,
    fields: Vec<(&'static str, Vec<u8>)>,
}

// Same two-component names as scripts/check_c10.py.
fn owner(path: &Path) -> Result<String> {
    let directory = path.parent().ok_or("missing module directory")?;
    if !directory
        .parent()
        .is_some_and(|p| p.ends_with("artifacts/compiled"))
        || path.extension().is_none_or(|s| s != "to")
    {
        return Err("expected artifacts/compiled/MODULE/NAME.to".into());
    }
    let module = directory
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid module")?;
    let name = path
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or("invalid name")?;
    for part in [module, name] {
        if part.is_empty()
            || !part
                .bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        {
            return Err("expected owner components matching [a-z0-9_]+".into());
        }
    }
    Ok(format!("{module}.{name}"))
}

fn extract(image: &[u8]) -> Result<Vector> {
    let verified = verify_contract_artifact(image)?;
    let manifest = ContractManifestC10V1::try_from(verified.manifest)?;
    if manifest.provenance.is_some() {
        return Err("expected an unsigned compiler manifest".into());
    }
    let limits = norito::DecodeLimits::new(
        LIMIT,
        LIMIT,
        LIMIT,
        LIMIT * 4,
        core::MAX_VALUE_NESTING_DEPTH,
    );
    let budget = DecodeBudgetContext::new(limits);
    let frame = manifest.signature_payload_bytes(&budget, LIMIT)?;
    let header = Header::read(&frame[..])?;
    if header.compression != Compression::None || header.flags != core::header_flags::COMPACT_LEN {
        return Err("expected an uncompressed compact Norito frame".into());
    }
    let payload = frame
        .len()
        .checked_sub(usize::try_from(header.length)?)
        .ok_or("invalid payload length")?;
    if frame
        .get(Header::SIZE..payload)
        .is_none_or(|pad| pad.iter().any(|&b| b != 0))
    {
        return Err("invalid header or padding".into());
    }

    // Check each field against its independent native serialization before
    // exporting it. Keep the order in sync with ManifestSignaturePayloadC10V1.
    let _flags = DecodeFlagsGuard::enter(header.flags);
    let mut rest = &frame[payload..];
    let mut fields = Vec::new();
    macro_rules! checked_fields {
        ($($field:ident),+ $(,)?) => {$(
            let (len, prefix) = core::read_len_from_slice_with_flags(rest, header.flags)?;
            let (raw, tail) = rest.get(prefix..).and_then(|s| s.split_at_checked(len))
                .ok_or(concat!("truncated field ", stringify!($field)))?;
            let mut encoded = Vec::new();
            core::serialize_to_buffer(&manifest.$field, &mut encoded)?;
            if raw != encoded {
                return Err(concat!("field encoding mismatch for ", stringify!($field)).into());
            }
            fields.push((stringify!($field), encoded));
            rest = tail;
        )+};
    }
    checked_fields!(
        seiyaku_name,
        code_hash,
        abi_hash,
        compiler_fingerprint,
        features_bitmap,
        access_set_hints,
        permissions,
        events,
        entrypoints,
        states,
        error_types,
        enum_types,
        error_messages,
        kotoba,
    );
    if !rest.is_empty() {
        return Err("unaccounted manifest payload bytes".into());
    }
    Ok(Vector { frame, fields })
}

fn main() -> Result<()> {
    let mut paths = env::args_os().skip(1).map(PathBuf::from);
    let dest = paths
        .next()
        .ok_or("usage: c10_publication_vectors NEW_DIRECTORY FILE.to ...")?;
    let mut vectors = BTreeMap::new();
    for path in paths {
        let key = owner(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        if vectors.contains_key(&key) {
            return Err(format!("duplicate owner {key}").into());
        }
        if !path.symlink_metadata()?.is_file() {
            return Err(format!("expected regular image file: {}", path.display()).into());
        }
        let vector = extract(&fs::read(&path)?).map_err(|e| format!("{}: {e}", path.display()))?;
        vectors.insert(key, vector);
    }
    if vectors.is_empty() {
        return Err("at least one public .to image is required".into());
    }

    // Validate the full input set before creating the output directory.
    fs::create_dir(&dest)?;
    for (key, vector) in vectors {
        let folder = dest.join(&key);
        fs::create_dir(&folder)?;
        for (name, bytes) in vector.fields {
            File::create_new(folder.join(format!("{name}.raw")))?.write_all(&bytes)?;
        }
        File::create_new(dest.join(format!("{key}.norito")))?.write_all(&vector.frame)?;
        println!("{key} {} bytes", vector.frame.len());
    }
    Ok(())
}
