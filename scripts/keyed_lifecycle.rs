// SPDX-License-Identifier: Apache-2.0
//! Join the complete approved call sequence to the authenticated definition
//! and incarnation tables. The trusted reader must supply the original
//! execution header, every consumed lifecycle seed and every applied step.
//! The two roots cannot reconstruct internal execution. Bound the input and
//! memory usage before processing, and keep all originals and results private.
use super::{
    Delivery, Page, Pin, Receipt, Table,
    effects::{Call, Change, Effect, Source},
    grants::{Approved, Operation, Review, Step},
    purposes::Ordinary,
};
use iroha_crypto::{Hash, HashOf};
use iroha_data_model::{
    Identifiable, NetworkId,
    asset::{AssetBalancePolicy, AssetDefinition, AssetDefinitionId, Mintable},
    block::BlockHeader,
    nexus::AxtAssetIncarnationV1,
    query::CommittedTransaction,
};
use norito::{
    codec::{decode_bare_with_layout, encode_adaptive},
    core::WireLayout,
};
use std::collections::BTreeMap;

/// Every call to next_lifecycle_transition_seed, in original order.
/// Pending contract transitions consume ordinals even without an asset write.
/// Fail closed on failed, reverted, unknown or otherwise unsupported consumers.
#[derive(Clone)]
pub enum Consumer {
    PendingContract,
    Registration {
        host: usize,
        definition: AssetDefinitionId,
    },
    Unsupported,
}

#[derive(Clone)]
pub struct Seed {
    pub ordinal: u64,
    pub consumer: Consumer,
}

pub struct Capture<'a> {
    pub identity: Hash,
    pub seeds: &'a [Seed],
}

pub struct Tables<'a> {
    pub definitions: &'a [Page<'a>],
    pub incarnations: &'a [Page<'a>],
}

pub struct History<'a> {
    /// StateTransaction::_curr_block.hash() observed at apply time.
    /// The final header can carry commitments added after this point.
    pub execution_header: HashOf<BlockHeader>,
    pub entries: &'a [Capture<'a>],
    pub opening: Tables<'a>,
    pub closing: Tables<'a>,
}

pub struct Installation {
    pub host: usize,
    pub ordinal: u64,
    pub definition: AssetDefinitionId,
    pub incarnation: AxtAssetIncarnationV1,
}

pub struct Checked {
    pub approved: Approved,
    pub registrations: Vec<Installation>,
}

// AssetDefinition equality compares identifiers only. Use the entire canonical
// encoding to compare the live record to each observation and endpoint.
#[derive(PartialEq, Eq)]
struct Live {
    definition: Vec<u8>,
    incarnation: Vec<u8>,
}

type Inventory = BTreeMap<Vec<u8>, Live>;

fn inventory<'a>(
    definitions: impl Iterator<Item = (&'a [u8], &'a [u8])>,
    incarnations: impl Iterator<Item = (&'a [u8], &'a [u8])>,
) -> Option<Inventory> {
    let mut tokens = BTreeMap::new();
    for (key, raw) in incarnations {
        let bytes = raw.strip_prefix(&[32])?.try_into().ok()?;
        let token = AxtAssetIncarnationV1::try_from_bytes(bytes).ok()?;
        if encode_adaptive(&token) != raw || tokens.insert(key, raw).is_some() {
            return None;
        }
    }
    let mut live = Inventory::new();
    for (key, raw) in definitions {
        let definition: AssetDefinition = decode_bare_with_layout(raw, WireLayout::Compact).ok()?;
        let id = AssetDefinitionId::from_uuid_bytes(definition.id().aid_bytes()).ok()?;
        if encode_adaptive(&id) != key || encode_adaptive(&definition) != raw {
            return None;
        }
        let incarnation = tokens.remove(key)?.to_vec();
        live.insert(
            key.to_vec(),
            Live {
                definition: raw.to_vec(),
                incarnation,
            },
        );
    }
    tokens.is_empty().then_some(live)
}

impl Tables<'_> {
    fn inventory(&self) -> Option<Inventory> {
        inventory(
            self.definitions
                .iter()
                .flat_map(|p| p.originals.iter().copied()),
            self.incarnations
                .iter()
                .flat_map(|p| p.originals.iter().copied()),
        )
    }
}

fn registrations(
    network: &NetworkId,
    header: &HashOf<BlockHeader>,
    entry: &Capture<'_>,
) -> Option<Vec<Installation>> {
    let mut next = 0_u64;
    let mut installed = Vec::new();
    for seed in entry.seeds {
        if seed.ordinal != next {
            return None;
        }
        next = next.checked_add(1)?;
        match &seed.consumer {
            Consumer::Unsupported => return None,
            Consumer::PendingContract => (),
            Consumer::Registration { host, definition } => {
                let incarnation = AxtAssetIncarnationV1::derive(
                    network,
                    definition,
                    header,
                    &entry.identity,
                    seed.ordinal,
                );
                incarnation.validate().ok()?;
                installed.push(Installation {
                    host: *host,
                    ordinal: seed.ordinal,
                    definition: definition.clone(),
                    incarnation,
                });
            }
        }
    }
    Some(installed)
}

fn register(
    state: &mut Inventory,
    host: usize,
    definition: &AssetDefinition,
    installed: &Installation,
) -> Option<()> {
    let key = encode_adaptive(definition.id());
    if host != installed.host
        || definition.id() != &installed.definition
        || state.contains_key(&key)
        || definition.balance_scope_policy() != AssetBalancePolicy::Global
        || definition.mintable() != Mintable::Once
        || !definition.total_quantity().is_zero()
    {
        return None;
    }
    // The Created event retains the original alias. Iroha stores it in the
    // alias indices and clears the field in world.asset_definitions.
    let mut stored = definition.clone();
    stored.alias = None;
    state.insert(
        key,
        Live {
            definition: encode_adaptive(&stored),
            incarnation: encode_adaptive(&installed.incarnation),
        },
    );
    Some(())
}

// contract_grants already checks amount, resolved wallet, authorization
// context, subject and effect ordinal. Replay the definition and supply here.
fn pay(
    state: &mut Inventory,
    definition: &AssetDefinition,
    op: &Ordinary,
    effect: &Effect,
) -> Option<()> {
    let live = state.get_mut(&effect.definition)?;
    if effect.definition != encode_adaptive(definition.id())
        || effect.incarnation != live.incarnation
        || encode_adaptive(definition) != live.definition
        || definition.balance_scope_policy() != AssetBalancePolicy::Global
        || matches!(definition.mintable(), Mintable::Limited(_))
    {
        return None;
    }
    let mut stored = definition.clone();
    let (before, after) = match (op, &effect.change) {
        (Ordinary::Direct(_), Change::Transfer { .. }) => return Some(()),
        (
            Ordinary::Mint(_, q),
            Change::Mint {
                supply_before,
                supply_after,
                ..
            },
        ) => {
            stored.consume_mintability().ok()?;
            stored.total_quantity = definition.total_quantity().checked_add(q).ok()?;
            (supply_before, supply_after)
        }
        (
            Ordinary::Burn(_, q),
            Change::Burn {
                supply_before,
                supply_after,
                ..
            },
        ) => {
            stored.total_quantity = definition.total_quantity().checked_sub(q).ok()?;
            (supply_before, supply_after)
        }
        _ => return None,
    };
    if *before != encode_adaptive(definition.total_quantity())
        || *after != encode_adaptive(stored.total_quantity())
    {
        return None;
    }
    live.definition = encode_adaptive(&stored);
    Some(())
}

fn apply(
    state: &mut Inventory,
    network: &NetworkId,
    header: &HashOf<BlockHeader>,
    entry: &Capture<'_>,
    call: &Call,
    steps: &[Step<'_>],
) -> Option<Vec<Installation>> {
    if call.entry_hash != encode_adaptive(&entry.identity) {
        return None;
    }
    let installed = registrations(network, header, entry)?;
    let mut records = installed.iter();
    let mut tape = call.statement.iter().flat_map(|s| &s.effects);
    for (host, step) in steps.iter().enumerate() {
        match step.operation {
            Operation::Registration(definition) => {
                register(state, host, definition, records.next()?)?
            }
            Operation::Payment { definition, op, .. } => pay(state, definition, op, tape.next()?)?,
        }
    }
    if records.next().is_some() || tape.next().is_some() {
        return None;
    }
    Some(installed)
}

impl Receipt<'_> {
    /// Require one complete capture per successful signed Network invocation.
    /// Only apply the result if the entire block succeeds. Check wallet rows,
    /// event evidence and provenance of all observations independently.
    pub fn contract_lifecycle(
        &self,
        pin: &Pin<'_>,
        committed: &[CommittedTransaction],
        expected: &[Delivery<'_>],
        source: Source<'_>,
        review: &Review<'_>,
        traces: &[&[Step<'_>]],
        history: &History<'_>,
    ) -> Option<Vec<Checked>> {
        // Genesis can seed missing incarnations without a transaction.
        if pin.height <= 1 {
            return None;
        }
        let approved = self.contract_grants(pin, committed, expected, source, review, traces)?;
        let History {
            execution_header,
            entries,
            opening,
            closing,
        } = history;
        if !self.tables(Table::Definitions, opening.definitions, closing.definitions)
            || !self.tables(
                Table::Incarnations,
                opening.incarnations,
                closing.incarnations,
            )
        {
            return None;
        }
        reconcile(
            pin.network,
            execution_header,
            approved,
            traces,
            entries,
            opening.inventory()?,
            closing.inventory()?,
        )
    }
}

fn reconcile(
    network: &NetworkId,
    execution_header: &HashOf<BlockHeader>,
    approved: Vec<Approved>,
    traces: &[&[Step<'_>]],
    entries: &[Capture<'_>],
    mut state: Inventory,
    closing: Inventory,
) -> Option<Vec<Checked>> {
    if entries.len() != approved.len() || traces.len() != approved.len() {
        return None;
    }
    let mut results = Vec::with_capacity(approved.len());
    for ((approved, entry), steps) in approved.into_iter().zip(entries).zip(traces) {
        let registrations = apply(
            &mut state,
            network,
            execution_header,
            entry,
            &approved.call,
            steps,
        )?;
        results.push(Checked {
            approved,
            registrations,
        });
    }
    (state == closing).then_some(results)
}

#[cfg(test)]
mod tests {
    // Exercise the private comparisons on synthetic projections. Grant,
    // signature, history and consensus checks are independent obligations.
    use super::*;
    use crate::{
        effects::{Balance, Statement},
        grants::Access,
        purposes::Leg,
    };
    use iroha_crypto::{Algorithm, PublicKey};
    use iroha_data_model::{
        Registrable, account::AccountId, asset::AssetId, permission::Permissions,
    };

    const ORDINAL: u64 = 258;

    struct Fixture {
        network: NetworkId,
        header: HashOf<BlockHeader>,
        identity: Hash,
        definition: AssetDefinition,
        token: AxtAssetIncarnationV1,
    }

    fn fixture() -> Fixture {
        let network = NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(Hash::new(
            b"synthetic genesis",
        )));
        let header = HashOf::from_untyped_unchecked(Hash::new(b"synthetic registration header"));
        let identity = Hash::new(b"synthetic registration entry");
        let mut point = [0x66; 32];
        point[0] = 0x58;
        let owner = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        let id = AssetDefinitionId::from_uuid_bytes(uuid).unwrap();
        let token = AxtAssetIncarnationV1::derive(&network, &id, &header, &identity, ORDINAL);
        let definition = AssetDefinition::numeric(id, "vector", AssetBalancePolicy::Global, None)
            .mintable_once()
            .build(&owner);
        Fixture {
            network,
            header,
            identity,
            definition,
            token,
        }
    }

    impl Fixture {
        fn seeds(&self) -> Vec<Seed> {
            (0..ORDINAL)
                .map(|ordinal| Seed {
                    ordinal,
                    consumer: Consumer::PendingContract,
                })
                .chain([Seed {
                    ordinal: ORDINAL,
                    consumer: Consumer::Registration {
                        host: 0,
                        definition: self.definition.id().clone(),
                    },
                }])
                .collect()
        }

        fn capture<'a>(&self, seeds: &'a [Seed]) -> Capture<'a> {
            Capture {
                identity: self.identity,
                seeds,
            }
        }

        fn live(&self, definition: &AssetDefinition) -> Inventory {
            let key = encode_adaptive(definition.id());
            inventory(
                [(key.as_slice(), encode_adaptive(definition).as_slice())].into_iter(),
                [(key.as_slice(), encode_adaptive(&self.token).as_slice())].into_iter(),
            )
            .unwrap()
        }

        fn id(&self) -> AssetId {
            AssetId::new(
                self.definition.id().clone(),
                self.definition.owned_by().clone(),
            )
        }

        fn effect(&self, change: Change) -> Effect {
            Effect {
                ordinal: 0,
                authority_digest: vec![],
                authorization_context: vec![],
                definition: encode_adaptive(self.definition.id()),
                incarnation: encode_adaptive(&self.token),
                amount: quantity(7),
                change,
            }
        }

        fn approved(&self, effects: Vec<Effect>) -> Approved {
            Approved {
                call: Call {
                    entry_index: 0,
                    entry_hash: encode_adaptive(&self.identity),
                    route: vec![],
                    dataspace: vec![],
                    statement: (!effects.is_empty()).then_some(Statement {
                        statement_index: 0,
                        slot: 0,
                        perm_root: vec![],
                        tx_set_hash: vec![],
                        effects_digest: vec![],
                        effects,
                    }),
                },
                paths: vec![],
            }
        }
    }

    fn quantity(n: u32) -> Vec<u8> {
        encode_adaptive(&iroha_data_model::prelude::Quantity::from(n))
    }

    fn balance() -> Balance {
        Balance {
            id: vec![],
            before: quantity(0),
            after: quantity(7),
        }
    }

    fn mint() -> Change {
        Change::Mint {
            balance: balance(),
            supply_before: quantity(0),
            supply_after: quantity(7),
        }
    }

    #[test]
    fn registration_and_mint() {
        let f = fixture();
        let seeds = f.seeds();
        let mut created = f.definition.clone();
        created.alias = Some("vector#universal".parse().unwrap());
        let register = Step {
            frames: &[],
            operation: Operation::Registration(&created),
        };
        let op = Ordinary::Mint(f.id(), 7_u32.into());
        let empty = Permissions::new();
        let issue = Step {
            frames: &[],
            operation: Operation::Payment {
                op: &op,
                definition: &f.definition,
                actor_before: Access {
                    account: f.definition.owned_by(),
                    direct: &empty,
                    roles: &[],
                },
            },
        };
        let mut closed = f.definition.clone();
        closed.total_quantity = 7_u32.into();
        closed.set_mintable(Mintable::Not);
        let steps = [register, issue];
        let run =
            |header: &HashOf<BlockHeader>, traces: &[&[Step<'_>]], entries: &[Capture<'_>], end| {
                reconcile(
                    &f.network,
                    header,
                    vec![f.approved(vec![f.effect(mint())])],
                    traces,
                    entries,
                    Inventory::new(),
                    end,
                )
            };
        let traces = [&steps[..]];
        let entries = [f.capture(&seeds)];
        let ok = run(&f.header, &traces, &entries, f.live(&closed)).unwrap();
        let receipt = &ok[0].registrations[0];
        assert_eq!((receipt.host, receipt.ordinal), (0, ORDINAL));
        // Same original as QuantityVectors.registration.
        assert_eq!(
            hex::encode(encode_adaptive(&receipt.incarnation)),
            "200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"
        );
        let wrong = HashOf::from_untyped_unchecked(Hash::new(b"different execution header"));
        assert!(run(&wrong, &traces, &entries, f.live(&closed)).is_none());
        assert!(run(&f.header, &traces, &[], f.live(&closed)).is_none());
        assert!(run(&f.header, &[], &entries, f.live(&closed)).is_none());
        assert!(run(&f.header, &traces, &entries, Inventory::new()).is_none());
        assert!(run(&f.header, &traces, &entries, f.live(&f.definition)).is_none());
        assert!(run(&f.header, &[&steps[..1]], &entries, f.live(&closed)).is_none());
        let mut altered = closed.clone();
        altered.alias = created.alias.clone();
        assert!(run(&f.header, &traces, &entries, f.live(&altered)).is_none());
        let mut altered = closed.clone();
        altered.set_mintable(Mintable::Once);
        assert!(run(&f.header, &traces, &entries, f.live(&altered)).is_none());
        let [register, issue] = steps;
        assert!(run(&f.header, &[&[issue, register]], &entries, f.live(&closed)).is_none());
    }

    #[test]
    fn seed_order_and_zero_effect_registration() {
        let f = fixture();
        let mut seeds = f.seeds();
        let call = f.approved(vec![]).call;
        let steps = [Step {
            frames: &[],
            operation: Operation::Registration(&f.definition),
        }];
        let check = |entry: Capture<'_>, mut state| {
            apply(&mut state, &f.network, &f.header, &entry, &call, &steps)?;
            (state == f.live(&f.definition)).then_some(())
        };
        assert!(check(f.capture(&seeds), Inventory::new()).is_some());
        assert!(check(f.capture(&seeds), f.live(&f.definition)).is_none());
        let wrong = Capture {
            identity: Hash::new(b"other"),
            seeds: &seeds,
        };
        assert!(check(wrong, Inventory::new()).is_none());
        assert!(check(f.capture(&seeds[1..]), Inventory::new()).is_none());
        assert!(check(f.capture(&seeds[..258]), Inventory::new()).is_none());
        seeds.swap(1, 2);
        assert!(check(f.capture(&seeds), Inventory::new()).is_none());
        seeds.swap(1, 2);
        seeds[0].consumer = Consumer::Unsupported;
        assert!(check(f.capture(&seeds), Inventory::new()).is_none());
        let mut seeds = f.seeds();
        let Consumer::Registration { host, .. } = &mut seeds[258].consumer else {
            unreachable!()
        };
        *host = 1;
        assert!(check(f.capture(&seeds), Inventory::new()).is_none());
        let mut seeds = f.seeds();
        seeds.push(Seed {
            ordinal: ORDINAL + 1,
            consumer: seeds[258].consumer.clone(),
        });
        assert!(check(f.capture(&seeds), Inventory::new()).is_none());
    }

    #[test]
    fn exact_keys_and_tokens() {
        let f = fixture();
        let key = encode_adaptive(f.definition.id());
        let raw = encode_adaptive(&f.definition);
        let token = encode_adaptive(&f.token);
        let d = (key.as_slice(), raw.as_slice());
        let t = (key.as_slice(), token.as_slice());
        let check = |defs: &[(&[u8], &[u8])], tokens: &[(&[u8], &[u8])]| {
            inventory(defs.iter().copied(), tokens.iter().copied()).is_some()
        };
        assert!(check(&[], &[]));
        assert!(check(&[d], &[t]));
        assert!(!check(&[d], &[]));
        assert!(!check(&[], &[t]));
        assert!(!check(&[d, d], &[t]));
        assert!(!check(&[d], &[t, t]));
        assert!(!check(&[(d.0, &raw[..raw.len() - 1])], &[t]));
        assert!(!check(&[d], &[(t.0, &token[..32])]));
        let mut empty = token.clone();
        empty[1..].fill(0);
        empty[32] = 1;
        assert!(!check(&[d], &[(t.0, &empty)]));
        for i in [0, 32] {
            let mut bad = token.clone();
            bad[i] ^= 1;
            assert!(!check(&[d], &[(t.0, &bad)]));
        }
        // Change both the table key and the nested identifier together.
        // Invalid version, variant and field framing must still be rejected.
        for (index, mask) in [(13, 0x10), (17, 0x80), (0, 1)] {
            let mut bad_key = key.clone();
            bad_key[index] ^= mask;
            let mut bad_raw = raw.clone();
            bad_raw[1 + index] ^= mask;
            assert!(!check(&[(&bad_key, &bad_raw)], &[(&bad_key, t.1)]));
        }
        let mut wrong = key.clone();
        wrong[1] ^= 1;
        assert!(!check(&[(&wrong, d.1)], &[(&wrong, t.1)]));
        assert!(!check(&[d], &[(&wrong, t.1)]));
    }

    #[test]
    fn supply_and_live_incarnation() {
        let f = fixture();
        let mut state = f.live(&f.definition);
        let issue = Ordinary::Mint(f.id(), 7_u32.into());
        let mut stale = f.effect(mint());
        stale.incarnation[4] ^= 1;
        assert!(pay(&mut state, &f.definition, &issue, &stale).is_none());
        let mut bad = f.effect(mint());
        let Change::Mint { supply_after, .. } = &mut bad.change else {
            unreachable!()
        };
        *supply_after = quantity(8);
        assert!(pay(&mut state, &f.definition, &issue, &bad).is_none());
        assert!(pay(&mut state, &f.definition, &issue, &f.effect(mint())).is_some());
        let mut minted = f.definition.clone();
        minted.total_quantity = 7_u32.into();
        minted.set_mintable(Mintable::Not);
        assert!(state == f.live(&minted));
        assert!(pay(&mut state, &minted, &issue, &f.effect(mint())).is_none());
        let transfer = Ordinary::Direct(Leg {
            source: f.id(),
            destination: f.id(),
            amount: 7_u32.into(),
        });
        let mut movement = f.effect(Change::Transfer {
            source: balance(),
            destination: balance(),
        });
        assert!(pay(&mut state, &minted, &transfer, &movement).is_some());
        movement.incarnation[4] ^= 1;
        assert!(pay(&mut state, &minted, &transfer, &movement).is_none());
        let burn = Ordinary::Burn(f.id(), 7_u32.into());
        let retire = f.effect(Change::Burn {
            balance: balance(),
            supply_before: quantity(7),
            supply_after: quantity(0),
        });
        assert!(pay(&mut state, &minted, &burn, &retire).is_some());
        minted.total_quantity = 0_u32.into();
        assert!(state == f.live(&minted));
        assert!(pay(&mut state, &minted, &burn, &retire).is_none());
    }
}
