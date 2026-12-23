// SPDX-License-Identifier: Apache-2.0
//! Replay ordinary asset authorization frames from independently approved
//! typed inputs. Keep subjects, resolved buckets and all frame bytes local.
//! A frame identifies a purpose. Permission, the issuing frame, the routing
//! decision and the original execution must be independently authenticated.
use super::effects::{Call, Change, Effect};
use iroha_crypto::Hash;
use iroha_data_model::{
    account::AccountId, asset::AssetId, block::proofs::fastpq_authority_digest_v1,
    prelude::Quantity, smart_contract::ContractAddress,
};
use norito::{codec::Encode, encode_canonical};

/// Resolved physical IDs, including each leg's actual balance scope.
#[derive(Clone)]
pub struct Leg {
    pub source: AssetId,
    pub destination: AssetId,
    pub amount: Quantity,
}

/// Only ordinary user-policy transfers and ordinary supply handlers.
/// Atomic groups share one commitment. Independent mode uses one singleton
/// per successful leg. Check all rejected legs against their separate receipts.
#[derive(Clone)]
pub enum Ordinary {
    Direct(Leg),
    Atomic(Vec<Leg>),
    IndependentSuccess(Leg),
    Mint(AssetId, Quantity),
    Burn(AssetId, Quantity),
}

pub struct Plan {
    authority: AccountId,
    operation: Ordinary,
}

/// The exact input to the Lean comparison, one record per approved group.
pub struct Purpose {
    pub subject: Vec<u8>,
    pub frames: Vec<Vec<u8>>,
    pub authority_digest: Vec<u8>,
    pub authorization_context: Vec<u8>,
    pub count: u32,
}

fn transfer_frames(authority: &AccountId, tag: &str, legs: &[Leg]) -> Option<Vec<Vec<u8>>> {
    if legs.is_empty()
        || legs.iter().any(|leg| {
            leg.amount.is_zero() || leg.source.definition() != leg.destination.definition()
        })
    {
        return None;
    }
    let bindings = legs
        .iter()
        .map(|leg| {
            (
                leg.source.clone(),
                leg.destination.clone(),
                leg.amount.clone(),
            )
        })
        .collect::<Vec<_>>();
    Some(vec![
        encode_canonical(&("user".to_owned(), Some(authority.clone()))).ok()?,
        encode_canonical(&("transaction".to_owned(), tag.to_owned(), Vec::<u8>::new())).ok()?,
        encode_canonical(&("User".to_owned(), Vec::<u8>::new())).ok()?,
        encode_canonical(&("Enforce".to_owned(), "implicit-receive".to_owned())).ok()?,
        encode_canonical(authority).ok()?,
        encode_canonical(&bindings).ok()?,
    ])
}

fn supply_frame(
    authority: &AccountId,
    id: &AssetId,
    amount: &Quantity,
    mint: bool,
) -> Option<Vec<u8>> {
    if amount.is_zero() {
        return None;
    }
    let purpose = if mint {
        "ordinary-mint"
    } else {
        "ordinary-burn"
    };
    encode_canonical(&(
        "iroha:fastpq:supply-authorization:v1".to_owned(),
        mint,
        purpose.to_owned(),
        Vec::<u8>::new(),
        authority.clone(),
        id.clone(),
        amount.clone(),
    ))
    .ok()
}

impl Ordinary {
    fn transfers(&self) -> Option<(&'static str, &[Leg])> {
        match self {
            Self::Direct(leg) => Some(("asset transfer", std::slice::from_ref(leg))),
            Self::Atomic(legs) => Some(("atomic asset transfer batch", legs)),
            Self::IndependentSuccess(leg) => Some((
                "independent asset transfer batch",
                std::slice::from_ref(leg),
            )),
            Self::Mint(..) | Self::Burn(..) => None,
        }
    }

    fn matches(&self, index: usize, effect: &Effect) -> bool {
        let same = |id: &AssetId, amount: &Quantity| {
            id.definition().encode() == effect.definition && amount.encode() == effect.amount
        };
        match (self, &effect.change) {
            (Self::Mint(id, q), Change::Mint { balance, .. })
            | (Self::Burn(id, q), Change::Burn { balance, .. }) => {
                index == 0 && same(id, q) && id.encode() == balance.id
            }
            (
                _,
                Change::Transfer {
                    source,
                    destination,
                },
            ) => self
                .transfers()
                .and_then(|(_, legs)| legs.get(index))
                .is_some_and(|leg| {
                    same(&leg.source, &leg.amount)
                        && leg.source.encode() == source.id
                        && leg.destination.encode() == destination.id
                }),
            _ => false,
        }
    }
}

impl Plan {
    pub fn account(authority: AccountId, operation: Ordinary) -> Self {
        Self {
            authority,
            operation,
        }
    }

    pub fn contract(address: &ContractAddress, operation: Ordinary) -> Self {
        Self::account(address.subject_id(), operation)
    }

    /// Construct a grant without consulting the reported effects. The caller
    /// bounds all original IDs, groups and aggregate allocation before use.
    pub fn purpose(&self) -> Option<Purpose> {
        let (frames, context, count) = match &self.operation {
            Ordinary::Mint(id, q) | Ordinary::Burn(id, q) => {
                let frame = supply_frame(
                    &self.authority,
                    id,
                    q,
                    matches!(self.operation, Ordinary::Mint(..)),
                )?;
                let context = Hash::new(&frame);
                (vec![frame], context, 1)
            }
            _ => {
                let (tag, legs) = self.operation.transfers()?;
                let count = u32::try_from(legs.len()).ok()?;
                let frames = transfer_frames(&self.authority, tag, legs)?;
                let mut preimage = b"iroha:fastpq:quantity-authorization:v1\0".to_vec();
                for frame in &frames {
                    preimage.extend_from_slice(&u64::try_from(frame.len()).ok()?.to_le_bytes());
                    preimage.extend_from_slice(frame);
                }
                (frames, Hash::new(preimage), count)
            }
        };
        Some(Purpose {
            subject: self.authority.encode(),
            frames,
            authority_digest: fastpq_authority_digest_v1(&self.authority).encode(),
            authorization_context: context.encode(),
            count,
        })
    }
}

/// Use on one complete result of Receipt::quantity_effects. No permission
/// is inferred from matching metadata. The Lean replay checks balances,
/// supplies, lifecycle and the signed operation list separately.
pub fn verify_call(call: &Call, plans: &[Plan]) -> Option<Vec<Purpose>> {
    let Some(statement) = &call.statement else {
        return plans.is_empty().then(Vec::new);
    };
    if statement.effects.is_empty() {
        return None;
    }
    u32::try_from(statement.effects.len()).ok()?;
    let mut rows = statement.effects.iter().enumerate();
    let mut approved = Vec::with_capacity(plans.len());
    for plan in plans {
        let purpose = plan.purpose()?;
        for index in 0..purpose.count {
            let (ordinal, effect) = rows.next()?;
            if u32::try_from(ordinal).ok()? != effect.ordinal
                || purpose.authority_digest != effect.authority_digest
                || purpose.authorization_context != effect.authorization_context
                || !plan.operation.matches(usize::try_from(index).ok()?, effect)
            {
                return None;
            }
        }
        approved.push(purpose);
    }
    rows.next().is_none().then_some(approved)
}

#[cfg(test)]
mod tests {
    use super::*;
    use iroha_crypto::{Algorithm, HashOf, PublicKey};
    use iroha_data_model::{
        NetworkId,
        asset::{AssetBalanceScope, AssetDefinitionId},
    };
    use iroha_model_base::topology::DataSpaceId;

    fn bucket(last: u8, scope: AssetBalanceScope) -> AssetId {
        let mut point = [0x66; 32];
        point[0] = 0x58;
        point[31] = last;
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        AssetId::with_scope(
            AssetDefinitionId::from_uuid_bytes(uuid).unwrap(),
            AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap()),
            scope,
        )
    }

    fn contract() -> ContractAddress {
        let network = NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(Hash::new(
            b"synthetic genesis",
        )));
        ContractAddress::derive(
            &network,
            bucket(0x66, AssetBalanceScope::Global).account(),
            7,
            DataSpaceId::new(4),
        )
        .unwrap()
    }

    fn cases() -> [(&'static str, Ordinary); 5] {
        let a = bucket(0x66, AssetBalanceScope::Global);
        let b = bucket(0xe6, AssetBalanceScope::Global);
        let scope = AssetBalanceScope::Dataspace(DataSpaceId::new(4));
        let x = bucket(0x66, scope);
        let y = bucket(0xe6, scope);
        let leg = |s, d, n: u32| Leg {
            source: s,
            destination: d,
            amount: n.into(),
        };
        [
            ("direct", Ordinary::Direct(leg(a.clone(), b.clone(), 7))),
            (
                "atomic",
                Ordinary::Atomic(vec![leg(x, y.clone(), 7), leg(y.clone(), y, 2)]),
            ),
            (
                "independent",
                Ordinary::IndependentSuccess(leg(b.clone(), b, 2)),
            ),
            ("mint", Ordinary::Mint(a.clone(), 5u32.into())),
            ("burn", Ordinary::Burn(a, 2u32.into())),
        ]
    }

    #[test]
    fn rejects_invalid_groups_and_binds_the_policy() {
        let address = contract();
        let build = |action| Plan::contract(&address, action).purpose();
        let a = bucket(0x66, AssetBalanceScope::Global);
        let b = bucket(0xe6, AssetBalanceScope::Global);
        let mut leg = Leg {
            source: a.clone(),
            destination: b,
            amount: 7u32.into(),
        };
        let direct = build(Ordinary::Direct(leg.clone())).unwrap();
        let singleton = build(Ordinary::Atomic(vec![leg.clone()])).unwrap();
        let independent = build(Ordinary::IndependentSuccess(leg.clone())).unwrap();
        assert_ne!(
            direct.authorization_context,
            singleton.authorization_context
        );
        assert_ne!(
            singleton.authorization_context,
            independent.authorization_context
        );
        assert_ne!(
            direct.authorization_context,
            independent.authorization_context
        );
        assert_eq!(direct.frames[5], singleton.frames[5]);
        assert!(build(Ordinary::Atomic(vec![])).is_none());
        assert!(build(Ordinary::Burn(a.clone(), 0u32.into())).is_none());
        assert!(build(Ordinary::Mint(a.clone(), 0u32.into())).is_none());
        leg.amount = 0u32.into();
        assert!(build(Ordinary::Direct(leg.clone())).is_none());
        leg.amount = 1u32.into();
        let mut uuid = a.definition().aid_bytes();
        uuid[0] ^= 1;
        leg.destination = AssetId::new(
            AssetDefinitionId::from_uuid_bytes(uuid).unwrap(),
            a.account().clone(),
        );
        assert!(build(Ordinary::Atomic(vec![leg])).is_none());
    }

    #[test]
    fn purpose_vectors() {
        let address = contract();
        println!(
            "\npurpose.authority={}",
            hex::encode(address.subject_id().encode())
        );
        for (name, operation) in cases() {
            let plan = Plan::contract(&address, operation);
            let purpose = plan.purpose().unwrap();
            let key = format!("purpose.{name}");
            match &plan.operation {
                Ordinary::Mint(id, q) | Ordinary::Burn(id, q) => {
                    println!("{key}.0.id={}", hex::encode(id.encode()));
                    println!("{key}.0.amount={}", hex::encode(q.encode()));
                }
                other => {
                    for (i, leg) in other.transfers().unwrap().1.iter().enumerate() {
                        println!("{key}.{i}.source={}", hex::encode(leg.source.encode()));
                        println!(
                            "{key}.{i}.destination={}",
                            hex::encode(leg.destination.encode())
                        );
                        println!("{key}.{i}.amount={}", hex::encode(leg.amount.encode()));
                    }
                }
            }
            for (i, frame) in purpose.frames.iter().enumerate() {
                println!("{key}.frame.{i}={}", hex::encode(frame));
            }
            println!(
                "{key}.digest={}",
                hex::encode(purpose.authorization_context)
            );
        }
    }
}
