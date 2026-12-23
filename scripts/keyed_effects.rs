// SPDX-License-Identifier: Apache-2.0
//! Offline quantity evidence for a complete successful Network execution.
//! The D7 manifest authenticates the source inventory and every nonempty
//! tape. Zero-supply registration has no tape effect. Check its lifecycle,
//! balance arithmetic, operation permissions and closing tables separately.
use super::{Delivery, Pin, Receipt};
use iroha_crypto::Hash;
use iroha_data_model::{
    asset::AssetId,
    fastpq::{
        FastpqExecutionBalanceV1, FastpqExecutionEffectContextV1,
        FastpqExecutionEffectKindV1 as Kind, FastpqExecutionEffectV1, FastpqExecutionEffectsV1,
        FastpqOrdinarySourceStatementArchiveV1, FastpqSourceEffectCoverageV1,
        FastpqSourceExecutionEntryV1, FastpqSourceExecutionKindV1, FastpqSourceRouteV1,
        FastpqSourceStatementContextV1, execution_effects_digest_v1,
        verify_fastpq_ordinary_source_statement_archive_v1,
    },
    prelude::Quantity,
    query::CommittedTransaction,
};
use norito::codec::encode_adaptive;
use std::collections::HashSet;

/// Bounded, independently obtained native originals. Supply one tape per
/// nonempty statement in order, with every call present in the inventory.
pub struct Source<'a> {
    pub entries: &'a [FastpqSourceExecutionEntryV1],
    pub archive: &'a FastpqOrdinarySourceStatementArchiveV1,
    pub tapes: &'a [FastpqExecutionEffectsV1],
}

/// Private typed projection. Quantities and identifiers use their bare
/// encodings. Digest arrays retain the original 32 bytes.
pub struct Call {
    pub entry_index: u32,
    pub entry_hash: Vec<u8>,
    pub route: Vec<u8>,
    pub dataspace: Vec<u8>,
    pub statement: Option<Statement>,
}

pub struct Statement {
    pub statement_index: u32,
    pub slot: u64,
    pub perm_root: Vec<u8>,
    pub tx_set_hash: Vec<u8>,
    pub effects_digest: Vec<u8>,
    pub effects: Vec<Effect>,
}

pub struct Effect {
    pub ordinal: u32,
    pub authority_digest: Vec<u8>,
    pub authorization_context: Vec<u8>,
    pub definition: Vec<u8>,
    pub incarnation: Vec<u8>,
    pub amount: Vec<u8>,
    pub change: Change,
}

pub struct Balance {
    pub id: Vec<u8>,
    pub before: Vec<u8>,
    pub after: Vec<u8>,
}

pub enum Change {
    Transfer {
        source: Balance,
        destination: Balance,
    },
    Mint {
        balance: Balance,
        supply_before: Vec<u8>,
        supply_after: Vec<u8>,
    },
    Burn {
        balance: Balance,
        supply_before: Vec<u8>,
        supply_after: Vec<u8>,
    },
}

fn balance(key: &FastpqExecutionBalanceV1, before: &Quantity, after: &Quantity) -> Balance {
    let id = AssetId::with_scope(key.asset.definition.clone(), key.account.clone(), key.scope);
    Balance {
        id: encode_adaptive(&id),
        before: encode_adaptive(before),
        after: encode_adaptive(after),
    }
}

fn effect(row: &FastpqExecutionEffectV1) -> Option<Effect> {
    let (asset, amount, change) = match &row.kind {
        Kind::Transfer(x) => {
            if x.source.asset != x.destination.asset {
                return None;
            }
            // A self-transfer still has two ordered observations.
            let source = balance(&x.source, &x.source_before, &x.source_after);
            let destination = balance(&x.destination, &x.destination_before, &x.destination_after);
            (
                &x.source.asset,
                &x.amount,
                Change::Transfer {
                    source,
                    destination,
                },
            )
        }
        Kind::Mint(x) | Kind::Burn(x) => {
            let balance = balance(&x.balance, &x.balance_before, &x.balance_after);
            let supply_before = encode_adaptive(&x.supply_before);
            let supply_after = encode_adaptive(&x.supply_after);
            let change = if matches!(row.kind, Kind::Mint(_)) {
                Change::Mint {
                    balance,
                    supply_before,
                    supply_after,
                }
            } else {
                Change::Burn {
                    balance,
                    supply_before,
                    supply_after,
                }
            };
            (&x.balance.asset, &x.amount, change)
        }
        Kind::Retire(_) => return None,
    };
    asset.incarnation.validate().ok()?;
    Some(Effect {
        ordinal: row.ordinal,
        authority_digest: encode_adaptive(&row.authority_digest),
        authorization_context: encode_adaptive(&row.authorization_context),
        definition: encode_adaptive(&asset.definition),
        incarnation: encode_adaptive(&asset.incarnation),
        amount: encode_adaptive(amount),
        change,
    })
}

fn checked(
    context: FastpqSourceStatementContextV1,
    ordinary_root: Hash,
    calls: impl ExactSizeIterator<Item = Hash>,
    source: Source<'_>,
) -> Option<Vec<Call>> {
    let Source {
        entries,
        archive,
        tapes,
    } = source;
    let bound = u32::try_from(calls.len()).ok()?;
    if entries.len() != calls.len()
        || archive.leaves.len() != tapes.len()
        || archive.manifest.coverage != FastpqSourceEffectCoverageV1::Complete
        || !verify_fastpq_ordinary_source_statement_archive_v1(
            archive,
            context,
            entries,
            ordinary_root,
            bound,
            bound,
        )
    {
        return None;
    }
    // The archive verifier checks increasing entry indices, consecutive
    // statement positions, and each leaf's identity, route and nonzero count.
    let mut statements = archive.leaves.iter().zip(tapes).peekable();
    let mut unique = HashSet::new();
    let mut results = Vec::with_capacity(entries.len());
    for (i, (entry, call)) in entries.iter().zip(calls).enumerate() {
        let entry_index = u32::try_from(i).ok()?;
        if entry.execution_kind != FastpqSourceExecutionKindV1::ExecutionCall
            || !matches!(entry.route, FastpqSourceRouteV1::Lane(_))
            || entry.entry_hash != call
            || !unique.insert(call)
        {
            return None;
        }
        let statement = if let Some((leaf, tape)) =
            statements.next_if(|(leaf, _)| leaf.entry_index == entry_index)
        {
            let expected = FastpqExecutionEffectContextV1 {
                source: context,
                entry: *entry,
            };
            if tape.context != expected
                || u32::try_from(tape.effects.len()).ok()? != leaf.effect_count
                || execution_effects_digest_v1(tape).ok()?.as_ref() != &leaf.effects_digest
            {
                return None;
            }
            // The native digest also checks zero-based contiguous ordinals.
            Some(Statement {
                statement_index: leaf.statement_index,
                slot: leaf.slot,
                perm_root: leaf.perm_root.to_vec(),
                tx_set_hash: leaf.tx_set_hash.to_vec(),
                effects_digest: leaf.effects_digest.to_vec(),
                effects: tape.effects.iter().map(effect).collect::<Option<_>>()?,
            })
        } else {
            None
        };
        results.push(Call {
            entry_index,
            entry_hash: encode_adaptive(&entry.entry_hash),
            route: encode_adaptive(&entry.route),
            dataspace: encode_adaptive(&entry.dataspace_id),
            statement,
        });
    }
    statements.next().is_none().then_some(results)
}

impl Receipt<'_> {
    /// Check the complete selection again on this exact receipt's block.
    /// The caller handles resource limits and authorized custody of all inputs.
    pub fn quantity_effects(
        &self,
        pin: &Pin<'_>,
        committed: &[CommittedTransaction],
        expected: &[Delivery<'_>],
        source: Source<'_>,
    ) -> Option<Vec<Call>> {
        Self::authenticate_complete(self.block, self.schema, pin, committed, expected)?;
        checked(
            FastpqSourceStatementContextV1 {
                network_id: *pin.network,
                height: pin.height,
            },
            self.block.execution().ordinary_writes_root,
            committed
                .iter()
                .map(|record| Hash::from(record.entrypoint().execution_call_hash())),
            source,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use iroha_crypto::{Algorithm, HashOf, PublicKey};
    use iroha_data_model::{
        NetworkId,
        account::AccountId,
        asset::{AssetBalanceScope, AssetDefinitionId},
        block::{BlockHeader, proofs::fastpq_authority_digest_v1},
        execution_witness::FASTPQ_ORDINARY_SOURCE_STATEMENTS_WITNESS_KEY_V1 as KEY,
        fastpq::{
            FASTPQ_ORDINARY_SOURCE_STATEMENT_ARCHIVE_VERSION_V1,
            FASTPQ_SOURCE_STATEMENT_MANIFEST_MAX_BYTES_V1, FastpqExecutionAssetV1,
            FastpqExecutionSupplyChangeV1, FastpqExecutionTransferV1,
            FastpqOrdinarySourceStatementLeafV1, FastpqSourceLaneV1,
            build_fastpq_ordinary_source_statement_manifest_v1,
        },
        nexus::AxtAssetIncarnationV1,
        smart_contract::ContractAddress,
        sumeragi_amx::write_set_root,
    };
    use iroha_model_base::topology::{DataSpaceId, LaneId};
    use norito::codec::Encode;

    const ORDINAL: u64 = 258;

    fn context() -> FastpqSourceStatementContextV1 {
        FastpqSourceStatementContextV1 {
            network_id: NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(Hash::new(
                b"synthetic genesis",
            ))),
            height: 42,
        }
    }

    fn registered() -> (FastpqExecutionAssetV1, HashOf<BlockHeader>, Hash) {
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        let definition = AssetDefinitionId::from_uuid_bytes(uuid).unwrap();
        let header = HashOf::from_untyped_unchecked(Hash::new(b"synthetic registration header"));
        let entry = Hash::new(b"synthetic registration entry");
        let incarnation = AxtAssetIncarnationV1::derive(
            &context().network_id,
            &definition,
            &header,
            &entry,
            ORDINAL,
        );
        (
            FastpqExecutionAssetV1 {
                definition,
                incarnation,
            },
            header,
            entry,
        )
    }

    fn bucket(last: u8) -> FastpqExecutionBalanceV1 {
        let mut point = [0x66; 32];
        point[0] = 0x58;
        point[31] = last;
        FastpqExecutionBalanceV1 {
            account: AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap()),
            asset: registered().0,
            scope: AssetBalanceScope::Global,
        }
    }

    fn authority() -> AccountId {
        ContractAddress::derive(
            &context().network_id,
            &bucket(0x66).account,
            7,
            DataSpaceId::new(4),
        )
        .unwrap()
        .subject_id()
    }

    fn records() -> (
        Vec<FastpqSourceExecutionEntryV1>,
        Vec<FastpqExecutionEffectsV1>,
    ) {
        let entries: Vec<_> = (0..4u8)
            .map(|i| FastpqSourceExecutionEntryV1 {
                entry_hash: Hash::new([i]),
                execution_kind: FastpqSourceExecutionKindV1::ExecutionCall,
                route: FastpqSourceRouteV1::Lane(FastpqSourceLaneV1 {
                    lane_id: LaneId::new(2),
                    lane_incarnation: Hash::new(b"synthetic lane"),
                }),
                dataspace_id: DataSpaceId::new(4),
            })
            .collect();
        let a = bucket(0x66);
        let b = bucket(0xe6);
        let transfer = |source, q: u32, before: u32, after: u32, credit: u32| {
            Kind::Transfer(FastpqExecutionTransferV1 {
                source,
                destination: b.clone(),
                amount: q.into(),
                source_before: before.into(),
                source_after: after.into(),
                destination_before: credit.into(),
                destination_after: (credit + q).into(),
            })
        };
        let supply = |q: u32, before: u32, after: u32| FastpqExecutionSupplyChangeV1 {
            balance: a.clone(),
            amount: q.into(),
            balance_before: before.into(),
            balance_after: after.into(),
            supply_before: (before + 7).into(),
            supply_after: (after + 7).into(),
        };
        let authority_digest = fastpq_authority_digest_v1(&authority());
        let tape = |i: usize, changes: Vec<Kind>| FastpqExecutionEffectsV1 {
            context: FastpqExecutionEffectContextV1 {
                source: context(),
                entry: entries[i],
            },
            effects: changes
                .into_iter()
                .enumerate()
                .map(|(j, kind)| FastpqExecutionEffectV1 {
                    ordinal: u32::try_from(j).unwrap(),
                    authority_digest,
                    authorization_context: Hash::new([i as u8, j as u8]),
                    kind,
                })
                .collect(),
        };
        let tapes = vec![
            tape(0, vec![transfer(a.clone(), 7, 10, 3, 0)]),
            tape(2, vec![transfer(b.clone(), 2, 7, 5, 5)]),
            tape(
                3,
                vec![Kind::Mint(supply(5, 3, 8)), Kind::Burn(supply(2, 8, 6))],
            ),
        ];
        (entries, tapes)
    }

    // A native single-write tree for synthetic offline checks only.
    fn archive(
        entries: &[FastpqSourceExecutionEntryV1],
        tapes: &[FastpqExecutionEffectsV1],
    ) -> (FastpqOrdinarySourceStatementArchiveV1, Hash) {
        let leaves: Vec<_> = tapes
            .iter()
            .enumerate()
            .map(|(index, tape)| {
                let entry = tape.context.entry;
                FastpqOrdinarySourceStatementLeafV1 {
                    source: context(),
                    statement_index: index as u32,
                    entry_index: entries.iter().position(|x| *x == entry).unwrap() as u32,
                    effect_count: tape.effects.len() as u32,
                    entry_hash: entry.entry_hash,
                    execution_kind: entry.execution_kind,
                    route: entry.route,
                    dataspace_id: entry.dataspace_id,
                    effects_digest: execution_effects_digest_v1(tape).unwrap().into(),
                    slot: 42_000_000,
                    perm_root: Hash::new(b"synthetic permission").into(),
                    tx_set_hash: Hash::new(b"synthetic wires").into(),
                }
            })
            .collect();
        let count = entries.len() as u32;
        let manifest = build_fastpq_ordinary_source_statement_manifest_v1(
            context(),
            entries,
            &leaves,
            count,
            count,
        )
        .unwrap();
        let bytes = norito::core::to_bytes_bounded(
            &manifest,
            FASTPQ_SOURCE_STATEMENT_MANIFEST_MAX_BYTES_V1,
        )
        .unwrap();
        let root = write_set_root([(KEY, bytes.as_slice())]).unwrap();
        (
            FastpqOrdinarySourceStatementArchiveV1 {
                version: FASTPQ_ORDINARY_SOURCE_STATEMENT_ARCHIVE_VERSION_V1,
                manifest,
                leaves,
                manifest_siblings: [Hash::new([]); 256],
            },
            root,
        )
    }

    fn read(
        entries: &[FastpqSourceExecutionEntryV1],
        tapes: &[FastpqExecutionEffectsV1],
    ) -> Option<Vec<Call>> {
        let (archive, root) = archive(entries, tapes);
        checked(
            context(),
            root,
            entries.iter().map(|entry| entry.entry_hash),
            Source {
                entries,
                archive: &archive,
                tapes,
            },
        )
    }

    #[test]
    fn complete_source_and_call_identity() {
        let (mut entries, tapes) = records();
        assert!(read(&[], &[]).unwrap().is_empty());
        let rows = read(&entries, &tapes).unwrap();
        assert_eq!(rows.len(), 4);
        assert!(rows[1].statement.is_none());
        assert_eq!(rows[2].statement.as_ref().unwrap().statement_index, 1);
        assert_eq!(rows[3].statement.as_ref().unwrap().effects.len(), 2);
        let original = entries[1];
        entries[1] = entries[0];
        assert!(read(&entries, &tapes).is_none());
        entries[1] = original;
        entries[1].execution_kind = FastpqSourceExecutionKindV1::ProtocolPurpose;
        assert!(read(&entries, &tapes).is_none());
        entries[1] = original;
        entries[1].route = FastpqSourceRouteV1::Unrouted;
        assert!(read(&entries, &tapes).is_none());
    }

    #[test]
    fn purpose_groups_bind_authenticated_quantities() {
        use super::super::purposes::{Leg, Ordinary, Plan, verify_call};
        let id = |last| {
            let owner = bucket(last);
            AssetId::with_scope(owner.asset.definition, owner.account, owner.scope)
        };
        let a = id(0x66);
        let b = id(0xe6);
        let first = Leg {
            source: a.clone(),
            destination: b.clone(),
            amount: 7u32.into(),
        };
        let second = Leg {
            source: b.clone(),
            destination: b.clone(),
            amount: 2u32.into(),
        };
        let plan = |action| Plan::account(authority(), action);
        let plans = [
            plan(Ordinary::Direct(first.clone())),
            plan(Ordinary::IndependentSuccess(second.clone())),
            plan(Ordinary::Mint(a.clone(), 5u32.into())),
            plan(Ordinary::Burn(a, 2u32.into())),
        ];
        let (entries, mut tapes) = records();
        let digest = |p: &Plan| {
            Hash::prehashed(
                p.purpose()
                    .unwrap()
                    .authorization_context
                    .try_into()
                    .unwrap(),
            )
        };
        for (row, p) in tapes.iter_mut().flat_map(|t| &mut t.effects).zip(&plans) {
            row.authorization_context = digest(p);
        }
        let mut calls = read(&entries, &tapes).unwrap();
        assert!(verify_call(&calls[0], &plans[..1]).is_some());
        assert!(verify_call(&calls[1], &[]).unwrap().is_empty());
        assert!(verify_call(&calls[1], &plans[..1]).is_none());
        assert!(verify_call(&calls[2], &plans[1..2]).is_some());
        assert!(verify_call(&calls[3], &plans[2..]).is_some());
        assert!(verify_call(&calls[3], &plans[2..3]).is_none());
        assert!(verify_call(&calls[3], &plans[1..]).is_none());
        let supply = calls[3].statement.as_mut().unwrap();
        supply.effects.swap(0, 1);
        assert!(verify_call(&calls[3], &plans[2..]).is_none());
        let supply = calls[3].statement.as_mut().unwrap();
        supply.effects.clear();
        assert!(verify_call(&calls[3], &[]).is_none());

        // A single atomic group includes both ordered legs and repeats the
        // shared digest, even for the trailing self-transfer.
        let atomic = plan(Ordinary::Atomic(vec![first.clone(), second.clone()]));
        let mut next = tapes[1].effects[0].clone();
        next.ordinal = 1;
        tapes[0].effects.push(next);
        for row in &mut tapes[0].effects {
            row.authorization_context = digest(&atomic);
        }
        let mut calls = read(&entries, &tapes).unwrap();
        let group = std::slice::from_ref(&atomic);
        assert_eq!(verify_call(&calls[0], group).unwrap()[0].count, 2);
        assert!(verify_call(&calls[0], &plans[..2]).is_none());
        assert!(verify_call(&calls[0], &[plan(Ordinary::Atomic(vec![second, first]))]).is_none());
        fn row(call: &mut Call) -> &mut Effect {
            &mut call.statement.as_mut().unwrap().effects[1]
        }
        let original = row(&mut calls[0]).amount.clone();
        row(&mut calls[0]).amount = encode_adaptive(&Quantity::from(3u32));
        assert!(verify_call(&calls[0], group).is_none());
        row(&mut calls[0]).amount = original;
        row(&mut calls[0]).ordinal = 0;
        assert!(verify_call(&calls[0], group).is_none());
        row(&mut calls[0]).ordinal = 1;
        row(&mut calls[0]).authority_digest[0] ^= 1;
        assert!(verify_call(&calls[0], group).is_none());
        row(&mut calls[0]).authority_digest[0] ^= 1;
        let Change::Transfer { destination, .. } = &mut row(&mut calls[0]).change else {
            unreachable!();
        };
        destination.id = encode_adaptive(&AssetId::with_scope(
            b.definition().clone(),
            b.account().clone(),
            AssetBalanceScope::Dataspace(DataSpaceId::new(4)),
        ));
        assert!(verify_call(&calls[0], group).is_none());
    }

    fn print_balance(key: &str, leg: &Balance) {
        println!("{key}.id={}", hex::encode(&leg.id));
        println!("{key}.before={}", hex::encode(&leg.before));
        println!("{key}.after={}", hex::encode(&leg.after));
    }

    // Select --exact effects::tests::effect_vectors --nocapture for Lean's
    // public test vectors. Only the synthetic originals above are printed.
    #[test]
    fn effect_vectors() {
        let (asset, header, entry) = registered();
        println!();
        println!("authority.subject={}", hex::encode(authority().encode()));
        println!(
            "d7.registration.network={}",
            hex::encode(context().network_id.as_bytes())
        );
        println!(
            "d7.registration.aid={}",
            hex::encode(asset.definition.aid_bytes())
        );
        println!("d7.registration.header={}", hex::encode(header.as_ref()));
        println!("d7.registration.entry={}", hex::encode(entry.as_ref()));
        println!(
            "d7.registration.definition={}",
            hex::encode(encode_adaptive(&asset.definition))
        );
        println!(
            "d7.registration.incarnation={}",
            hex::encode(encode_adaptive(&asset.incarnation))
        );
        println!(
            "d7.registration.entry_hash={}",
            hex::encode(encode_adaptive(&entry))
        );
        println!("d7.registration.ordinal={ORDINAL}");
        let (entries, tapes) = records();
        for call in read(&entries, &tapes).unwrap() {
            let key = format!("d7.{}", call.entry_index);
            println!("{key}.entry_hash={}", hex::encode(call.entry_hash));
            println!("{key}.route={}", hex::encode(call.route));
            println!("{key}.dataspace={}", hex::encode(call.dataspace));
            let Some(statement) = call.statement else {
                continue;
            };
            println!("{key}.statement_index={}", statement.statement_index);
            println!("{key}.slot={}", statement.slot);
            println!("{key}.perm_root={}", hex::encode(statement.perm_root));
            println!("{key}.tx_set_hash={}", hex::encode(statement.tx_set_hash));
            println!(
                "{key}.effects_digest={}",
                hex::encode(statement.effects_digest)
            );
            for row in statement.effects {
                let key = format!("{key}.{}", row.ordinal);
                println!(
                    "{key}.authority_digest={}",
                    hex::encode(row.authority_digest)
                );
                println!(
                    "{key}.authorization_context={}",
                    hex::encode(row.authorization_context)
                );
                println!("{key}.definition={}", hex::encode(row.definition));
                println!("{key}.incarnation={}", hex::encode(row.incarnation));
                println!("{key}.amount={}", hex::encode(row.amount));
                match &row.change {
                    Change::Transfer {
                        source,
                        destination,
                    } => {
                        println!("{key}.kind=transfer");
                        print_balance(&format!("{key}.source"), source);
                        print_balance(&format!("{key}.destination"), destination);
                    }
                    Change::Mint {
                        balance,
                        supply_before,
                        supply_after,
                    }
                    | Change::Burn {
                        balance,
                        supply_before,
                        supply_after,
                    } => {
                        let kind = if matches!(row.change, Change::Mint { .. }) {
                            "mint"
                        } else {
                            "burn"
                        };
                        println!("{key}.kind={kind}");
                        print_balance(&format!("{key}.balance"), balance);
                        println!("{key}.supply_before={}", hex::encode(supply_before));
                        println!("{key}.supply_after={}", hex::encode(supply_after));
                    }
                }
            }
        }
    }

    #[test]
    fn rejects_disagreements_and_unsupported_changes() {
        let (entries, tapes) = records();
        let (evidence, root) = archive(&entries, &tapes);
        let calls = || entries.iter().map(|entry| entry.entry_hash);
        let source = || Source {
            entries: &entries,
            archive: &evidence,
            tapes: &tapes,
        };
        assert!(checked(context(), Hash::new(b"wrong"), calls(), source()).is_none());
        assert!(checked(context(), root, calls().rev(), source()).is_none());
        assert!(checked(context(), root, calls().skip(1), source()).is_none());
        assert!(
            checked(
                FastpqSourceStatementContextV1 {
                    height: 43,
                    ..context()
                },
                root,
                calls(),
                source()
            )
            .is_none()
        );
        let mut altered = evidence.clone();
        altered.leaves.swap(0, 1);
        assert!(
            checked(
                context(),
                root,
                calls(),
                Source {
                    archive: &altered,
                    ..source()
                }
            )
            .is_none()
        );
        let mut altered = evidence.clone();
        altered.manifest.coverage = FastpqSourceEffectCoverageV1::Unsupported;
        assert!(
            checked(
                context(),
                root,
                calls(),
                Source {
                    archive: &altered,
                    ..source()
                }
            )
            .is_none()
        );
        let reject = |changed: &[FastpqExecutionEffectsV1]| {
            assert!(
                checked(
                    context(),
                    root,
                    calls(),
                    Source {
                        tapes: changed,
                        ..source()
                    }
                )
                .is_none()
            );
        };
        reject(&tapes[..2]);
        let mut changed = tapes.clone();
        changed.swap(0, 1);
        reject(&changed);
        let mut changed = tapes.clone();
        changed[2].effects.pop();
        reject(&changed);
        let mut changed = tapes.clone();
        changed[2].effects.swap(0, 1);
        reject(&changed);
        let mut changed = tapes.clone();
        changed[0].effects[0].authority_digest = Hash::new(b"wrong authority");
        reject(&changed);
        let mut changed = tapes.clone();
        changed[0].effects[0].kind = Kind::Retire(registered().0);
        assert!(read(&entries, &changed).is_none());
    }
}
