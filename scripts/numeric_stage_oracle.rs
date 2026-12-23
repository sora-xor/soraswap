// SPDX-License-Identifier: Apache-2.0
//! Offline comparison for synthetic numeric fixtures. Reads one
//! `frame|envelope|record 0|1|2 bytesHex` per line, with `-` for empty bytes.
//! Outputs `ok kind mantissa scale` or `no` in order. A malformed test line or an unexpected
//! execution failure exits nonzero, so neither can count as a decoder refusal.
//!
//! Build with the Iroha toolchain and matching debug rlibs from one build.
//! From the SoraSwap root, set `deps` to the Iroha target/debug/deps directory
//! and `primitives`, `ivm`, and `abi` to the full library paths there.
//!
//! ```bash
//! compiler=$(cd ../iroha && rustup which rustc)
//! work=$(mktemp -d "$PWD/tmp/numeric-stage.XXXXXXXX")
//! "$compiler" --edition 2024 -Dwarnings -L "dependency=$deps" \
//!   --extern "iroha_primitives=$primitives" --extern "ivm=$ivm" \
//!   --extern "ivm_abi=$abi" scripts/numeric_stage_oracle.rs -o "$work/oracle"
//! "$work/oracle" < "$cases"
//! ```

use iroha_primitives::numeric_abi::{DecimalValueV1, IntValueV1, QuantityValueV1};
use ivm::{IVM, ProgramMetadata, encoding::wide, host::DefaultHost};
use ivm_abi::{
    VMError, VmTrap, numeric_tlv, pointer_abi::validate_tlv_bytes,
    private_input::PrivateInputKindV1 as Kind, syscalls::SYSCALL_GET_PRIVATE_INPUT,
};
use std::io::{self, BufRead, Write};

// A decoder refusal is distinct from an accepted frame that cannot
// reproduce its own bytes. Always fail on the latter, even in a negative case.
type Decoded = io::Result<Option<(String, u32)>>;

fn roundtrip(bytes: &[u8], encoded: Result<Vec<u8>, impl std::fmt::Debug>) -> io::Result<()> {
    match encoded {
        Ok(wire) if wire == bytes => Ok(()),
        Ok(_) => Err(io::Error::other("accepted noncanonical bytes")),
        Err(e) => Err(io::Error::other(format!(
            "failed to encode accepted value {e:?}"
        ))),
    }
}

fn frame(kind: Kind, bytes: &[u8]) -> Decoded {
    match kind {
        Kind::Int => {
            let Ok(value) = IntValueV1::decode_frame(bytes) else {
                return Ok(None);
            };
            roundtrip(bytes, value.encode_frame())?;
            Ok(Some((value.as_int().to_string(), 0)))
        }
        Kind::Decimal => {
            let Ok(value) = DecimalValueV1::decode_frame(bytes) else {
                return Ok(None);
            };
            roundtrip(bytes, value.encode_frame())?;
            let number = value.as_numeric();
            Ok(Some((number.mantissa().to_string(), number.scale())))
        }
        Kind::Quantity => {
            let Ok(value) = QuantityValueV1::decode_frame(bytes) else {
                return Ok(None);
            };
            roundtrip(bytes, value.encode_frame())?;
            let number = value.as_quantity();
            Ok(Some((number.mantissa().to_string(), number.scale())))
        }
    }
}

fn envelope(kind: Kind, bytes: &[u8]) -> Decoded {
    let Ok(tlv) = validate_tlv_bytes(bytes) else {
        return Ok(None);
    };
    if tlv.type_id != kind.pointer_type() {
        return Ok(None);
    }
    let value = frame(kind, tlv.payload)?;
    if value.is_some() {
        roundtrip(
            bytes,
            numeric_tlv::encode_envelope(tlv.type_id, tlv.payload),
        )?;
    }
    Ok(value)
}

// Give each record a fresh transport and execute a single metered read.
// Oversize inputs fail transport admission before the VM is constructed.
fn record(kind: Kind, bytes: Vec<u8>) -> Decoded {
    let single = read_packet(kind, vec![bytes.clone()], 0)?;
    // The selected bytes stay fixed. Vary both their position and the
    // contents of every other row, at the transport size limits.
    for index in [0, 63] {
        for filler in [vec![0xa5; 512], Vec::new()] {
            let mut packet = vec![filler; 64];
            packet[index] = bytes.clone();
            if read_packet(kind, packet, index)? != single {
                return Err(io::Error::other(format!(
                    "unused rows changed the result at index {index}"
                )));
            }
        }
    }
    Ok(single)
}

fn read_packet(kind: Kind, packet: Vec<Vec<u8>>, index: usize) -> Decoded {
    // The fixed header plus both compact fields occupy 54 bytes for
    // every canonical V1 numeric payload. Retain only a synthetic copy.
    let payload = packet[index].get(54..).map(<[u8]>::to_vec);
    let oversize = packet.len() > 64 || packet.iter().any(|row| row.len() > 512);
    let host = match DefaultHost::with_encoded_private_inputs(packet) {
        Ok(host) if !oversize => host,
        Ok(_) => return Err(io::Error::other("oversize transport admitted")),
        Err(VMError::Trap(VmTrap::NoritoInvalid)) if oversize => return Ok(None),
        Err(e) => return Err(io::Error::other(format!("transport error {e:?}"))),
    };
    let mut program = ProgramMetadata {
        mode: ivm::ivm_mode::ZK,
        max_cycles: 2,
        ..ProgramMetadata::default()
    }
    .encode();
    program.extend_from_slice(&wide::encode_scall(SYSCALL_GET_PRIVATE_INPUT).to_le_bytes());
    program.extend_from_slice(&wide::encode_halt().to_le_bytes());
    let mut vm = IVM::new(2053);
    vm.set_host(host);
    vm.load_program(&program).expect("load read and halt");
    vm.alloc_heap(0x10000).expect("allocate fixture heap");
    vm.set_register(10, index as u64);
    vm.set_register(11, kind.tag());
    let result = vm.run();
    match (
        result,
        vm.remaining_gas(),
        vm.register(10),
        vm.registers.tag(10),
    ) {
        (Ok(()), 0, 0x110000, true) => {
            let payload = payload.ok_or_else(|| io::Error::other("short record accepted"))?;
            let expected = numeric_tlv::encode_envelope(kind.pointer_type(), &payload)
                .map_err(|_| io::Error::other("accepted payload cannot be wrapped"))?;
            let mut written = vec![0; expected.len()];
            vm.memory
                .load_bytes(0x110000, &mut written)
                .map_err(|_| io::Error::other("missing synthetic VM bytes"))?;
            let end = 0x110000 + (expected.len() as u64).next_multiple_of(8);
            if written != expected || vm.alloc_heap(0).ok() != Some(end) {
                return Err(io::Error::other("wrong envelope or cursor"));
            }
            let value = envelope(kind, &written)?
                .ok_or_else(|| io::Error::other("VM delivered invalid envelope"))?;
            Ok(Some(value))
        }
        (Err(VMError::Trap(VmTrap::NoritoInvalid)), 0, selected, false)
            if selected == index as u64 =>
        {
            if vm.alloc_heap(0).ok() != Some(0x110000) {
                return Err(io::Error::other("invalid record advanced heap cursor"));
            }
            Ok(None)
        }
        state => Err(io::Error::other(format!("unexpected VM state {state:?}"))),
    }
}

fn case(line: &str) -> Option<(Kind, Decoded)> {
    let mut fields = line.split_ascii_whitespace();
    let mode = fields.next()?;
    let kind = Kind::from_tag(fields.next()?.parse().ok()?)?;
    let hex = fields.next()?;
    if fields.next().is_some() {
        return None;
    }
    let bytes = if hex == "-" {
        Vec::new()
    } else {
        if !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        hex.as_bytes()
            .chunks_exact(2)
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok())
            .collect::<Option<Vec<u8>>>()?
    };
    match mode {
        "frame" => Some((kind, frame(kind, &bytes))),
        "envelope" => Some((kind, envelope(kind, &bytes))),
        "record" => Some((kind, record(kind, bytes))),
        _ => None,
    }
}

fn main() -> io::Result<()> {
    // Unused payloads still count towards transport admission. Check the
    // same rejected all-empty replacement as the Lean erasure proof.
    read_packet(Kind::Int, vec![vec![], vec![0; 513]], 0)?;
    read_packet(Kind::Int, vec![vec![]; 65], 0)?;
    let mut output = io::stdout().lock();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let (kind, decoded) = case(&line?).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("invalid fixture line {}", i + 1),
            )
        })?;
        match decoded.map_err(|e| io::Error::other(format!("fixture {}: {e}", i + 1)))? {
            Some((m, scale)) => writeln!(output, "ok {} {m} {scale}", kind.tag())?,
            None => writeln!(output, "no")?,
        }
    }
    Ok(())
}
