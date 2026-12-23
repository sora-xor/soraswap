// SPDX-License-Identifier: Apache-2.0
//! Private offline projection of the certified external event stream.
//! Positions refer to the entire block. A transfer and its two balance
//! deltas describe one movement. Events alone do not identify their caller.
use super::Receipt;
use iroha_crypto::{HashOf, MerkleTree, MerkleTreeCommitment};
use iroha_data_model::{
    Identifiable,
    events::{
        EventBox,
        data::prelude::{AssetDefinitionEvent, AssetEvent, DataEvent, DomainEvent},
    },
};
use norito::codec::encode_adaptive;

type Bytes = Vec<u8>;

/// Bare originals for private comparison. Keep these and the input events local.
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Indexed {
    pub position: u64,
    pub domain: Option<Bytes>,
    pub effect: Effect,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Effect {
    Created {
        id: Bytes,
        value: Bytes,
    },
    Added {
        id: Bytes,
        amount: Bytes,
    },
    Removed {
        id: Bytes,
        amount: Bytes,
    },
    Transferred {
        source: Bytes,
        destination: Bytes,
        amount: Bytes,
    },
    DefinitionCreated {
        id: Bytes,
        definition: Bytes,
    },
    TotalQuantityChanged {
        id: Bytes,
        total: Bytes,
    },
    MintabilityChangedDetailed {
        id: Bytes,
        amount: Bytes,
        authority: Bytes,
    },
}

fn asset(event: &AssetEvent) -> Option<Effect> {
    Some(match event {
        AssetEvent::Created(x) => Effect::Created {
            id: encode_adaptive(x.id()),
            value: encode_adaptive(x.value()),
        },
        AssetEvent::Added(x) => Effect::Added {
            id: encode_adaptive(&x.asset),
            amount: encode_adaptive(&x.amount),
        },
        AssetEvent::Removed(x) => Effect::Removed {
            id: encode_adaptive(&x.asset),
            amount: encode_adaptive(&x.amount),
        },
        AssetEvent::Transferred(x) => Effect::Transferred {
            source: encode_adaptive(&x.source),
            destination: encode_adaptive(&x.destination),
            amount: encode_adaptive(&x.amount),
        },
        AssetEvent::Deleted(_)
        | AssetEvent::MetadataInserted(_)
        | AssetEvent::MetadataRemoved(_)
        | AssetEvent::BatchTransferOutcome(_) => return None,
    })
}

fn definition(event: &AssetDefinitionEvent) -> Option<Effect> {
    Some(match event {
        AssetDefinitionEvent::Created(x) => Effect::DefinitionCreated {
            id: encode_adaptive(x.id()),
            definition: encode_adaptive(x),
        },
        AssetDefinitionEvent::TotalQuantityChanged(x) => Effect::TotalQuantityChanged {
            id: encode_adaptive(&x.asset_definition),
            total: encode_adaptive(&x.total_amount),
        },
        AssetDefinitionEvent::MintabilityChangedDetailed(x) => Effect::MintabilityChangedDetailed {
            id: encode_adaptive(&x.asset_definition),
            amount: encode_adaptive(&x.minted_amount),
            authority: encode_adaptive(&x.authority),
        },
        AssetDefinitionEvent::Deleted(_)
        | AssetDefinitionEvent::MetadataInserted(_)
        | AssetDefinitionEvent::MetadataRemoved(_)
        | AssetDefinitionEvent::MintabilityChanged(_)
        | AssetDefinitionEvent::OwnerChanged(_) => return None,
    })
}

fn checked(
    expected: Option<MerkleTreeCommitment<EventBox>>,
    events: &[EventBox],
) -> Option<Vec<Indexed>> {
    if events.is_empty() {
        return expected.is_none().then(Vec::new);
    }
    let commitment = expected?;
    if u64::try_from(events.len()).ok()? != commitment.leaf_count().get() {
        return None;
    }
    let root = MerkleTree::<EventBox>::root_from_typed_leaves(events.iter().map(HashOf::new))?;
    if &root != commitment.root() {
        return None;
    }
    let mut projected = Vec::new();
    for (i, event) in events.iter().enumerate() {
        let EventBox::Data(data) = event else {
            continue;
        };
        let (domain, effect) = match data.as_ref() {
            DataEvent::Asset(x) => (None, asset(x)?),
            DataEvent::AssetDefinition(x) => (None, definition(x)?),
            DataEvent::Domain(DomainEvent::Asset(x)) => {
                (Some(encode_adaptive(&x.domain)), asset(&x.event)?)
            }
            DataEvent::Domain(DomainEvent::AssetDefinition(x)) => {
                (Some(encode_adaptive(&x.domain)), definition(&x.event)?)
            }
            _ => continue,
        };
        projected.push(Indexed {
            position: u64::try_from(i).ok()?,
            domain,
            effect,
        });
    }
    Some(projected)
}

impl Receipt<'_> {
    /// Authenticate every original before filtering unrelated families.
    /// Missing, reordered or unsupported asset data invalidates the projection.
    pub fn asset_events(&self, events: &[EventBox]) -> Option<Vec<Indexed>> {
        checked(self.block.execution().event_commitment, events)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use iroha_crypto::{Algorithm, Hash, PublicKey};
    use iroha_data_model::{
        Registrable,
        account::AccountId,
        asset::{
            Asset, AssetBalancePolicy, AssetDefinition, AssetDefinitionId, AssetId, AssetValue,
        },
        events::{
            data::prelude::{
                AssetChanged, AssetDefinitionMintabilityChanged,
                AssetDefinitionTotalQuantityChanged, AssetTransferred,
            },
            time::{TimeEvent, TimeInterval},
        },
        prelude::Quantity,
    };
    use iroha_model_base::domain::DomainId;
    use std::num::NonZeroU64;

    // Construct a materialized native tree from the canonical bare bytes.
    fn commitment(events: &[EventBox]) -> Option<MerkleTreeCommitment<EventBox>> {
        events
            .iter()
            .map(|e| HashOf::from_untyped_unchecked(Hash::new(encode_adaptive(e))))
            .collect::<MerkleTree<EventBox>>()
            .commitment()
    }

    fn time(since_ms: u64) -> EventBox {
        EventBox::Time(TimeEvent {
            interval: TimeInterval {
                since_ms,
                length_ms: 1,
            },
        })
    }

    #[test]
    fn authenticates_even_filtered_events() {
        let events = [time(1), time(2), time(3)];
        let root = commitment(&events).unwrap();
        assert_eq!(checked(None, &[]), Some(vec![]));
        assert_eq!(checked(Some(root), &events), Some(vec![]));
        assert!(checked(Some(root), &[]).is_none());
        assert!(checked(None, &events).is_none());
        assert!(checked(Some(root), &events[..2]).is_none());
        let wrong = MerkleTreeCommitment::new(*root.root(), NonZeroU64::new(4).unwrap());
        assert!(checked(Some(wrong), &events).is_none());
        assert!(checked(Some(root), &[time(1), time(2), time(4)]).is_none());
        assert!(checked(Some(root), &[time(2), time(1), time(3)]).is_none());
    }

    fn synthetic_ids() -> (AccountId, AccountId, AssetDefinitionId) {
        // Two fixed public points for synthetic accounts.
        let mut point = [0x66; 32];
        point[0] = 0x58;
        let owner = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
        point[31] = 0xe6;
        let other = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        let id = AssetDefinitionId::from_uuid_bytes(uuid).unwrap();
        (owner, other, id)
    }

    fn print_root(label: &str, events: &[EventBox]) {
        let tree = commitment(events).unwrap();
        let count = tree.leaf_count().get();
        assert_eq!(count, u64::try_from(events.len()).unwrap());
        assert!(checked(Some(tree), events).is_some());
        println!("{label}.root.{count}={}", hex::encode(tree.root().as_ref()));
    }

    // Select only this test with --exact asset_events::tests::event_vectors --nocapture.
    // Print public fixtures exclusively. No execution or network data is loaded.
    #[test]
    fn event_vectors() {
        println!(); // Keep the harness's test name off the first vector line.
        let clock = [1, 2, 3, 4, 5, 6, 7].map(time);
        for (i, event) in clock.iter().enumerate() {
            let raw = encode_adaptive(event);
            assert!(raw.len() < 128);
            println!("time.{i}={}", hex::encode(raw));
        }
        for size in [1, 2, 3, 5, 7] {
            print_root("time", &clock[..size]);
        }

        let (owner, other, id) = synthetic_ids();
        let source = AssetId::new(id.clone(), owner);
        let destination = AssetId::new(id, other);
        let amount = Quantity::from(7_u32);
        let events = [
            AssetEvent::Removed(AssetChanged {
                asset: source.clone(),
                amount: amount.clone(),
            }),
            AssetEvent::Added(AssetChanged {
                asset: destination.clone(),
                amount: amount.clone(),
            }),
            AssetEvent::Transferred(AssetTransferred {
                source: source.clone(),
                destination: destination.clone(),
                amount: amount.clone(),
            }),
        ]
        .map(|event| EventBox::Data(DataEvent::asset(event, None).into()));
        let source = encode_adaptive(&source);
        let destination = encode_adaptive(&destination);
        let amount = encode_adaptive(&amount);
        let trace = checked(commitment(&events), &events).unwrap();
        let effects = [
            Effect::Removed {
                id: source.clone(),
                amount: amount.clone(),
            },
            Effect::Added {
                id: destination.clone(),
                amount: amount.clone(),
            },
            Effect::Transferred {
                source: source.clone(),
                destination: destination.clone(),
                amount: amount.clone(),
            },
        ];
        assert_eq!(trace.len(), events.len());
        println!("transfer.source={}", hex::encode(source));
        println!("transfer.destination={}", hex::encode(destination));
        println!("transfer.amount={}", hex::encode(amount));
        for (i, event) in events.iter().enumerate() {
            assert_eq!(trace[i].position, i as u64);
            assert_eq!(trace[i].domain, None);
            assert_eq!(trace[i].effect, effects[i]);
            println!("transfer.{i}={}", hex::encode(encode_adaptive(event)));
        }
        print_root("transfer", &events);
    }

    #[test]
    fn projects_original_positions_and_scopes() {
        let (owner, other, id) = synthetic_ids();
        let def = AssetDefinition::numeric(id.clone(), "vector", AssetBalancePolicy::Global, None)
            .build(&owner);
        let a = AssetId::new(id.clone(), owner.clone());
        let b = AssetId::new(id.clone(), other);
        let q = Quantity::from(7_u32);
        let domain = DomainId::try_new("wonderland", "universal").unwrap();
        let asset = |event, d| EventBox::Data(DataEvent::asset(event, d).into());
        let definition = |event, d| EventBox::Data(DataEvent::asset_definition(event, d).into());
        let scoped = Some(domain.clone());
        let events = [
            definition(AssetDefinitionEvent::Created(def.clone()), None),
            time(1),
            asset(
                AssetEvent::Created(Asset::new(a.clone(), q.clone())),
                scoped.clone(),
            ),
            definition(
                AssetDefinitionEvent::TotalQuantityChanged(AssetDefinitionTotalQuantityChanged {
                    asset_definition: id.clone(),
                    total_amount: q.clone(),
                }),
                scoped.clone(),
            ),
            definition(
                AssetDefinitionEvent::MintabilityChangedDetailed(
                    AssetDefinitionMintabilityChanged {
                        asset_definition: id.clone(),
                        minted_amount: q.clone(),
                        authority: owner.clone(),
                    },
                ),
                None,
            ),
            asset(
                AssetEvent::Removed(AssetChanged {
                    asset: a.clone(),
                    amount: q.clone(),
                }),
                None,
            ),
            asset(
                AssetEvent::Added(AssetChanged {
                    asset: b.clone(),
                    amount: q.clone(),
                }),
                scoped.clone(),
            ),
            asset(
                AssetEvent::Transferred(AssetTransferred {
                    source: a.clone(),
                    destination: b.clone(),
                    amount: q.clone(),
                }),
                scoped.clone(),
            ),
        ];
        let rows = checked(commitment(&events), &events).unwrap();
        let quantity = encode_adaptive(&AssetValue::new(q));
        let key = encode_adaptive(&id);
        let left = encode_adaptive(&a);
        let right = encode_adaptive(&b);
        let scope = Some(encode_adaptive(&domain));
        println!("scope.domain={}", hex::encode(encode_adaptive(&domain)));
        println!("scope.definition={}", hex::encode(encode_adaptive(&def)));
        println!("scope.id={}", hex::encode(&key));
        println!("scope.authority={}", hex::encode(encode_adaptive(&owner)));
        for (i, event) in events.iter().enumerate() {
            println!("scope.{i}={}", hex::encode(encode_adaptive(event)));
        }
        assert_eq!(
            rows.iter().map(|r| r.position).collect::<Vec<_>>(),
            [0, 2, 3, 4, 5, 6, 7]
        );
        assert_eq!(
            rows.iter().map(|r| &r.domain).collect::<Vec<_>>(),
            [&None, &scope, &scope, &None, &None, &scope, &scope]
        );
        assert_eq!(
            rows.into_iter().map(|r| r.effect).collect::<Vec<_>>(),
            [
                Effect::DefinitionCreated {
                    id: key.clone(),
                    definition: encode_adaptive(&def)
                },
                Effect::Created {
                    id: left.clone(),
                    value: quantity.clone()
                },
                Effect::TotalQuantityChanged {
                    id: key.clone(),
                    total: quantity.clone()
                },
                Effect::MintabilityChangedDetailed {
                    id: key,
                    amount: quantity.clone(),
                    authority: encode_adaptive(&owner)
                },
                Effect::Removed {
                    id: left.clone(),
                    amount: quantity.clone()
                },
                Effect::Added {
                    id: right.clone(),
                    amount: quantity.clone()
                },
                Effect::Transferred {
                    source: left,
                    destination: right,
                    amount: quantity
                },
            ]
        );
        for rejected in [
            asset(AssetEvent::Deleted(a), scoped),
            definition(AssetDefinitionEvent::MintabilityChanged(id), None),
        ] {
            let stream = [time(1), rejected];
            assert!(checked(commitment(&stream), &stream).is_none());
        }
    }
}
