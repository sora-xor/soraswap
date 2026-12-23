// SPDX-License-Identifier: Apache-2.0
//! Canonical private input to the Lean review. The caller must authenticate
//! all historical observations and bound the cost of inputs, including
//! native Norito encoding. The byte budget bounds the exported message.
//! Keep the message, intermediate records and any signatures private.
use super::{
    Delivery, Page, Pin, Receipt, Table,
    effects::{Balance, Call, Change, Effect, Source},
    grants::{Grant, Review, Step},
    lifecycle::{Capture, Checked, Consumer, History},
};
use iroha_data_model::{
    events::EventBox, query::CommittedTransaction,
    smart_contract::manifest::EntrypointAuthorizationV1,
};
use norito::codec::encode_adaptive;

const DOMAIN: &[u8] = b"soraswap:certified-asset-review:v1\0";

/// All private inputs must describe the same authenticated block.
pub struct Evidence<'a> {
    pub committed: &'a [CommittedTransaction],
    pub expected: &'a [Delivery<'a>],
    pub source: Source<'a>,
    pub policy: &'a Review<'a>,
    pub steps: &'a [&'a [Step<'a>]],
    pub history: &'a History<'a>,
    pub events: &'a [EventBox],
    pub opening_assets: &'a [Page<'a>],
    pub closing_assets: &'a [Page<'a>],
}

impl Receipt<'_> {
    /// Only release an entire checked projection to the trusted verifier.
    /// This does not independently certify a supplied execution trace or
    /// implement the Lean comparison of events, wallets and permissions.
    pub fn export_review(
        &self,
        pin: &Pin<'_>,
        evidence: Evidence<'_>,
        max_bytes: usize,
    ) -> Option<Vec<u8>> {
        let Evidence {
            committed,
            expected,
            source,
            policy,
            steps,
            history,
            events,
            opening_assets,
            closing_assets,
        } = evidence;
        // contract_lifecycle calls quantity_effects through contract_grants.
        // Its complete delivery proof gives the two counts and all positions.
        let checked =
            self.contract_lifecycle(pin, committed, expected, source, policy, steps, history)?;
        self.asset_events(events)?;
        if !self.tables(Table::Assets, opening_assets, closing_assets) {
            return None;
        }
        let execution = self.block.execution();
        Projection {
            pin,
            parent: execution.parent_world_state_root.as_ref(),
            result: execution.world_state_root.as_ref(),
            deliveries: expected,
            events,
            opening_assets,
            closing_assets,
            history,
            checked: &checked,
        }
        .encode(max_bytes)
    }
}

struct Projection<'a> {
    pin: &'a Pin<'a>,
    parent: &'a [u8; 32],
    result: &'a [u8; 32],
    deliveries: &'a [Delivery<'a>],
    events: &'a [EventBox],
    opening_assets: &'a [Page<'a>],
    closing_assets: &'a [Page<'a>],
    history: &'a History<'a>,
    checked: &'a [Checked],
}

impl Projection<'_> {
    fn encode(&self, limit: usize) -> Option<Vec<u8>> {
        let count = self.deliveries.len();
        if self.checked.len() != count || self.history.entries.len() != count {
            return None;
        }
        let mut w = Writer::new(limit);
        w.raw(DOMAIN)?;
        w.bytes(self.pin.network.as_bytes())?;
        w.nat(self.pin.height)?;
        w.bytes(self.pin.header.as_ref())?;
        w.bytes(&self.pin.schema)?;
        w.byte(1)?; // SumeragiRootScope::Global
        w.bytes(self.parent)?;
        w.bytes(self.result)?;
        // Complete coverage equates both tree counts and the delivery count.
        w.size(count)?;
        w.size(count)?;
        w.size(count)?;
        for (i, tx) in self.deliveries.iter().enumerate() {
            w.size(i)?;
            w.bytes(tx.payload)?;
            w.bytes(tx.signature)?;
            w.size(i)?;
        }
        w.list(self.events, |w, event| w.bytes(&encode_adaptive(event)))?;
        w.cells(self.opening_assets)?;
        w.cells(self.history.opening.definitions)?;
        w.cells(self.closing_assets)?;
        w.cells(self.history.closing.definitions)?;
        w.cells(self.history.opening.incarnations)?;
        w.cells(self.history.closing.incarnations)?;
        w.list(self.checked, |w, checked| w.call(&checked.approved.call))?;
        w.bytes(self.history.execution_header.as_ref())?;
        w.list(self.history.entries, Writer::clock)?;
        w.list(self.checked, |w, checked| {
            w.list(&checked.approved.paths, |w, path| {
                w.list(path, Writer::frame)
            })
        })?;
        Some(w.out)
    }
}

/// Every byte string and every list has its own length, even if empty.
/// Integers, including lengths, use shortest-form unsigned LEB128.
struct Writer {
    limit: usize,
    out: Vec<u8>,
}

impl Writer {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            out: Vec::new(),
        }
    }

    fn raw(&mut self, block: &[u8]) -> Option<()> {
        if self.out.len().checked_add(block.len())? > self.limit {
            return None;
        }
        self.out.try_reserve(block.len()).ok()?;
        self.out.extend_from_slice(block);
        Some(())
    }

    fn byte(&mut self, tag: u8) -> Option<()> {
        self.raw(&[tag])
    }

    fn nat(&mut self, mut n: u64) -> Option<()> {
        while n >= 128 {
            self.byte(0x80 | (n & 0x7f) as u8)?;
            n >>= 7;
        }
        self.byte(n as u8)
    }

    fn size(&mut self, n: usize) -> Option<()> {
        self.nat(u64::try_from(n).ok()?)
    }

    fn bytes(&mut self, field: &[u8]) -> Option<()> {
        self.size(field.len())?;
        self.raw(field)
    }

    fn list<T>(&mut self, items: &[T], emit: impl Fn(&mut Self, &T) -> Option<()>) -> Option<()> {
        self.size(items.len())?;
        for item in items {
            emit(self, item)?;
        }
        Some(())
    }

    fn cells(&mut self, pages: &[Page<'_>]) -> Option<()> {
        let total = pages
            .iter()
            .try_fold(0_usize, |n, page| n.checked_add(page.originals.len()))?;
        self.size(total)?;
        for page in pages {
            for &(key, value) in page.originals {
                self.bytes(key)?;
                self.bytes(value)?;
            }
        }
        Some(())
    }

    fn call(&mut self, call: &Call) -> Option<()> {
        self.nat(call.entry_index.into())?;
        self.bytes(&call.entry_hash)?;
        self.bytes(&call.route)?;
        self.bytes(&call.dataspace)?;
        let Some(statement) = &call.statement else {
            return self.byte(0);
        };
        self.byte(1)?;
        self.nat(statement.statement_index.into())?;
        self.nat(statement.slot)?;
        self.bytes(&statement.perm_root)?;
        self.bytes(&statement.tx_set_hash)?;
        self.bytes(&statement.effects_digest)?;
        self.list(&statement.effects, Self::effect)
    }

    fn balance(&mut self, leg: &Balance) -> Option<()> {
        self.bytes(&leg.id)?;
        self.bytes(&leg.before)?;
        self.bytes(&leg.after)
    }

    fn effect(&mut self, effect: &Effect) -> Option<()> {
        self.nat(effect.ordinal.into())?;
        self.bytes(&effect.authority_digest)?;
        self.bytes(&effect.authorization_context)?;
        self.bytes(&effect.definition)?;
        self.bytes(&effect.incarnation)?;
        self.bytes(&effect.amount)?;
        match &effect.change {
            Change::Transfer {
                source,
                destination,
            } => {
                self.byte(0)?;
                self.balance(source)?;
                self.balance(destination)
            }
            Change::Mint {
                balance,
                supply_before,
                supply_after,
            } => {
                self.byte(1)?;
                self.balance(balance)?;
                self.bytes(supply_before)?;
                self.bytes(supply_after)
            }
            Change::Burn {
                balance,
                supply_before,
                supply_after,
            } => {
                self.byte(2)?;
                self.balance(balance)?;
                self.bytes(supply_before)?;
                self.bytes(supply_after)
            }
        }
    }

    fn clock(&mut self, capture: &Capture<'_>) -> Option<()> {
        self.bytes(capture.identity.as_ref())?;
        self.list(capture.seeds, |w, seed| {
            w.nat(seed.ordinal)?;
            match &seed.consumer {
                Consumer::PendingContract => w.byte(0),
                Consumer::Registration { host, definition } => {
                    w.byte(1)?;
                    w.size(*host)?;
                    w.bytes(&encode_adaptive(definition))
                }
                Consumer::Unsupported => None,
            }
        })
    }

    fn frame(&mut self, grant: &Grant) -> Option<()> {
        self.bytes(grant.subject.address.as_str().as_bytes())?;
        self.bytes(&grant.subject.account)?;
        self.bytes(&grant.caller)?;
        self.bytes(grant.code.as_ref())?;
        self.nat(grant.revision)?;
        self.bytes(grant.entrypoint.as_bytes())?;
        match &grant.authorization {
            EntrypointAuthorizationV1::Anyone => self.byte(0),
            EntrypointAuthorizationV1::Permission(name) => {
                self.byte(1)?;
                self.bytes(name.as_ref().as_bytes())
            }
            EntrypointAuthorizationV1::RuntimeLifecycle => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        effects::Statement,
        grants::{Approved, Deployment},
        lifecycle::{Seed, Tables},
    };
    use super::*;
    use iroha_allocation::AllocationBudget;
    use iroha_crypto::{Algorithm, Hash, HashOf, PublicKey};
    use iroha_data_model::{
        NetworkId,
        account::AccountId,
        asset::AssetDefinitionId,
        block::BlockHeader,
        events::time::{TimeEvent, TimeInterval},
        nexus::AxtAssetIncarnationV1,
        sumeragi_finality::keyed_state::KeyedStateTreeV1,
    };
    use iroha_model_base::topology::DataSpaceId;

    fn hash(b: u8) -> Hash {
        Hash::prehashed([b; 32])
    }

    fn header(b: u8) -> HashOf<BlockHeader> {
        HashOf::from_untyped_unchecked(hash(b))
    }

    fn leg(id: u8, before: u8, after: u8) -> Balance {
        Balance {
            id: vec![id],
            before: vec![before],
            after: vec![after],
        }
    }

    // This public test exercises only the wire projection. The transaction,
    // event, proof and cell fixtures do not purport to form a verified block.
    fn fixture<T>(test: impl FnOnce(Projection<'_>) -> T) -> T {
        let network = NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(Hash::new(
            b"synthetic genesis",
        )));
        let pin = Pin {
            network: &network,
            height: 258,
            header: header(3),
            schema: [4; 32],
        };
        let deliveries = [
            Delivery {
                payload: &[10, 11],
                signature: &[12],
            },
            Delivery {
                payload: &[13],
                signature: &[14, 15],
            },
        ];
        let events = [1, 2].map(|since_ms| {
            EventBox::Time(TimeEvent {
                interval: TimeInterval {
                    since_ms,
                    length_ms: 1,
                },
            })
        });
        let budget = AllocationBudget::new(1 << 22);
        let tree = KeyedStateTreeV1::new(pin.schema, &budget);
        let proof = tree.prove_range(Table::Assets.id(), &[], None, 1).unwrap();
        let pages = |rows: &'static [(&'static [u8], &'static [u8])]| Page {
            proof: &proof,
            upper: None,
            originals: rows,
        };
        let opening_assets = [pages(&[(&[1], &[101])]), pages(&[(&[2], &[102])])];
        let closing_assets = [pages(&[(&[4], &[104])])];
        let opening = Tables {
            definitions: &[pages(&[(&[3], &[103])])],
            incarnations: &[pages(&[(&[6], &[106])])],
        };
        let closing = Tables {
            definitions: &[pages(&[(&[5], &[105])])],
            incarnations: &[pages(&[(&[7], &[107])])],
        };
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        let definition = AssetDefinitionId::from_uuid_bytes(uuid).unwrap();
        let seeds = [
            Seed {
                ordinal: 0,
                consumer: Consumer::PendingContract,
            },
            Seed {
                ordinal: 1,
                consumer: Consumer::Registration {
                    host: 0,
                    definition: definition.clone(),
                },
            },
        ];
        let entries = [
            Capture {
                identity: hash(11),
                seeds: &seeds,
            },
            Capture {
                identity: hash(13),
                seeds: &[],
            },
        ];
        let history = History {
            execution_header: header(9),
            entries: &entries,
            opening,
            closing,
        };
        let token = AxtAssetIncarnationV1::derive(
            &network,
            &definition,
            &history.execution_header,
            &hash(11),
            1,
        );
        let effect = |i: u8, amount: u8, change| Effect {
            ordinal: i.into(),
            authority_digest: vec![40 + i],
            authorization_context: vec![50 + i],
            definition: encode_adaptive(&definition),
            incarnation: encode_adaptive(&token),
            amount: vec![amount],
            change,
        };
        let statement = Statement {
            statement_index: 0,
            slot: 16384,
            perm_root: vec![21],
            tx_set_hash: vec![22],
            effects_digest: vec![23],
            effects: vec![
                effect(
                    0,
                    7,
                    Change::Mint {
                        balance: leg(1, 0, 7),
                        supply_before: vec![0],
                        supply_after: vec![7],
                    },
                ),
                effect(
                    1,
                    2,
                    Change::Transfer {
                        source: leg(1, 7, 5),
                        destination: leg(2, 0, 2),
                    },
                ),
                effect(
                    2,
                    1,
                    Change::Burn {
                        balance: leg(2, 2, 1),
                        supply_before: vec![7],
                        supply_after: vec![6],
                    },
                ),
            ],
        };
        let mut point = [0x66; 32];
        point[0] = 0x58;
        let deployer = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
        let subject = |nonce| {
            Deployment {
                deployer: deployer.clone(),
                space: DataSpaceId::new(4),
                nonce,
            }
            .derive(&network)
            .unwrap()
        };
        let asset_ops = || EntrypointAuthorizationV1::Permission("AssetOps".parse().unwrap());
        let root = |selector: &str, rule| Grant {
            subject: subject(7),
            caller: encode_adaptive(&deployer),
            code: hash(31),
            revision: 1,
            entrypoint: selector.into(),
            authorization: rule,
        };
        let route = || root("route", EntrypointAuthorizationV1::Anyone);
        let child = |selector: &str| Grant {
            subject: subject(8),
            caller: subject(7).account,
            code: hash(33),
            revision: 130,
            entrypoint: selector.into(),
            authorization: asset_ops(),
        };
        let checked = [
            Checked {
                approved: Approved {
                    call: Call {
                        entry_index: 0,
                        entry_hash: hash(11).as_ref().to_vec(),
                        route: vec![16],
                        dataspace: vec![17],
                        statement: None,
                    },
                    paths: vec![vec![root("register", asset_ops())]],
                },
                registrations: vec![],
            },
            Checked {
                approved: Approved {
                    call: Call {
                        entry_index: 1,
                        entry_hash: hash(13).as_ref().to_vec(),
                        route: vec![18],
                        dataspace: vec![19],
                        statement: Some(statement),
                    },
                    paths: vec![
                        vec![route(), child("issue")],
                        vec![route()],
                        vec![route(), child("burn")],
                    ],
                },
                registrations: vec![],
            },
        ];
        test(Projection {
            pin: &pin,
            parent: &[5; 32],
            result: &[7; 32],
            deliveries: &deliveries,
            events: &events,
            opening_assets: &opening_assets,
            closing_assets: &closing_assets,
            history: &history,
            checked: &checked,
        })
    }

    #[test]
    fn export_vector() {
        let bytes = fixture(|record| record.encode(4096).unwrap());
        println!("\nexport.message={}", hex::encode(bytes));
    }

    #[test]
    fn lengths_and_limits() {
        let mut w = Writer::new(32);
        for n in [0, 127, 128, 16383, 16384, u64::MAX] {
            w.nat(n).unwrap();
        }
        assert_eq!(hex::encode(w.out), "007f8001ff7f808001ffffffffffffffffff01");
        fixture(|mut record| {
            let bytes = record.encode(4096).unwrap();
            assert_eq!(record.encode(bytes.len()).unwrap(), bytes);
            assert!(record.encode(bytes.len() - 1).is_none());
            assert!(record.encode(0).is_none());
            record.checked = &record.checked[..1];
            assert!(record.encode(4096).is_none());
        });
    }

    #[test]
    fn unsupported_tags() {
        fixture(|record| {
            let frame = record.checked[0].approved.paths[0][0]
                .subject
                .address
                .clone();
            let grant = &record.checked[0].approved.paths[0][0];
            let unsupported = Grant {
                subject: super::super::grants::Subject {
                    address: frame,
                    identifier: vec![],
                    account: vec![],
                    digest: vec![],
                },
                caller: vec![],
                code: grant.code,
                revision: grant.revision,
                entrypoint: grant.entrypoint.clone(),
                authorization: EntrypointAuthorizationV1::RuntimeLifecycle,
            };
            assert!(Writer::new(4096).frame(&unsupported).is_none());
        });
        let seeds = [Seed {
            ordinal: 0,
            consumer: Consumer::Unsupported,
        }];
        let trace = Capture {
            identity: hash(11),
            seeds: &seeds,
        };
        assert!(Writer::new(4096).clock(&trace).is_none());
    }
}
