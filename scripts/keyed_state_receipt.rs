// SPDX-License-Identifier: Apache-2.0
//! Offline boundary for the keyed State profile. Import into a trusted
//! reader with Iroha's verified block and independently selected schema.
//! Never grant authority to a decoded root, transaction, or page.
use iroha_crypto::HashOf;
use iroha_data_model::{
    NetworkId,
    block::{BlockHeader, consensus::SumeragiRootScope},
    query::CommittedTransaction,
    sumeragi_finality::{
        KeyedStateRowsV1, SelectedStateSchemaV1, VerifiedSumeragiBlock,
        keyed_state::{StateKeyV1, StateRangeProofV1},
    },
    transaction::TransactionEntrypoint,
};
use iroha_model_base::state_path::StatePath;
use norito::codec::encode_adaptive;
use std::collections::HashSet;

#[path = "keyed_asset_events.rs"]
pub mod asset_events;
#[path = "keyed_effects.rs"]
pub mod effects;
#[path = "keyed_export.rs"]
pub mod export;
#[path = "keyed_grants.rs"]
pub mod grants;
#[path = "keyed_lifecycle.rs"]
pub mod lifecycle;
#[path = "keyed_purposes.rs"]
pub mod purposes;

/// Independent selection. Obtain this from the caller's trusted chain context.
pub struct Pin<'a> {
    pub network: &'a NetworkId,
    pub height: u64,
    pub header: HashOf<BlockHeader>,
    pub schema: [u8; 32],
}

/// Independently approved canonical payload and primary transaction signature.
/// A multisig primary is the first member signature in canonical bundle order.
/// Do not pass the HTTP request signature or its signing message here.
pub struct Delivery<'a> {
    pub payload: &'a [u8],
    pub signature: &'a [u8],
}

pub struct Page<'a> {
    pub upper: Option<&'a [u8]>,
    pub originals: &'a [(&'a [u8], &'a [u8])],
    pub proof: &'a StateRangeProofV1,
}

#[derive(Clone, Copy)]
pub enum Table {
    Contract,
    Assets,
    Definitions,
    Incarnations,
}

impl Table {
    fn id(self) -> &'static str {
        match self {
            Self::Contract => "world.smart_contract_state",
            Self::Assets => "world.assets",
            Self::Definitions => "world.asset_definitions",
            Self::Incarnations => "world.axt_asset_incarnations",
        }
    }
}

fn complete(schema: &[u8; 32], root: &[u8; 32], table: Table, pages: &[Page<'_>]) -> bool {
    let mut lower: &[u8] = &[];
    for (i, page) in pages.iter().enumerate() {
        if !page
            .proof
            .verify(schema, root, table.id(), lower, page.upper, page.originals)
        {
            return false;
        }
        let Some(next) = page.upper else {
            return i + 1 == pages.len();
        };
        lower = next;
    }
    false
}

fn ordered_indices<T>(
    committed: &[T],
    expected: &[Delivery<'_>],
    verify: impl Fn(&T, &Delivery<'_>) -> Option<u32>,
) -> Option<Vec<u32>> {
    if committed.len() != expected.len() {
        return None;
    }
    let mut seen = HashSet::new();
    let mut indices = Vec::with_capacity(expected.len());
    for (record, delivery) in committed.iter().zip(expected) {
        let index = verify(record, delivery)?;
        if indices.last().is_some_and(|prev| *prev >= index) || !seen.insert(delivery.payload) {
            return None;
        }
        indices.push(index);
    }
    Some(indices)
}

fn full_coverage(
    input_count: u64,
    output_count: u64,
    inputs: &[u32],
    outputs: impl ExactSizeIterator<Item = u32>,
) -> bool {
    u64::try_from(outputs.len()) == Ok(input_count)
        && input_count == output_count
        && inputs.len() == outputs.len()
        && inputs
            .iter()
            .zip(outputs)
            .enumerate()
            .all(|(i, (&input, output))| u32::try_from(i) == Ok(input) && output == input)
}

/// Both roots come from the same authenticated execution. A previous
/// block's post-execution root may precede publication of the parent state.
pub struct Receipt<'a> {
    block: &'a VerifiedSumeragiBlock,
    schema: &'a SelectedStateSchemaV1,
}

impl<'a> Receipt<'a> {
    pub fn authenticate(
        block: &'a VerifiedSumeragiBlock,
        schema: &'a SelectedStateSchemaV1,
        pin: &Pin<'_>,
        committed: &CommittedTransaction,
        expected: Delivery<'_>,
    ) -> Option<Self> {
        Self::authenticate_ordered(
            block,
            schema,
            pin,
            std::slice::from_ref(committed),
            &[expected],
        )
        .map(|(receipt, _)| receipt)
    }

    /// Return the authenticated Network input indices in the supplied order.
    /// The caller selects every relevant delivery and supplies the original
    /// order. Gaps may contain unrelated inputs. An empty selection attests
    /// only to the pinned block and schema, never the absence of other effects.
    pub fn authenticate_ordered(
        block: &'a VerifiedSumeragiBlock,
        schema: &'a SelectedStateSchemaV1,
        pin: &Pin<'_>,
        committed: &[CommittedTransaction],
        expected: &[Delivery<'_>],
    ) -> Option<(Self, Vec<u32>)> {
        if block.root_scope() != SumeragiRootScope::Global
            || block.height() < 2
            || block.height() != pin.height
            || block.header().hash() != pin.header
            || block.commitment().schedule.current.network_id != *pin.network
            || schema.digest() != pin.schema
        {
            return None;
        }
        let indices = ordered_indices(committed, expected, |record, expected| {
            block
                .verify_committed_transaction(pin.network, record)
                .ok()?;
            let TransactionEntrypoint::External(tx) = record.entrypoint() else {
                return None;
            };
            // The block verifier above checks the single signature or the
            // entire bundle and its threshold. Require the bound witness's
            // primary-signature check before comparing the detached bytes.
            tx.bound_authority_witness().ok()?.referenced_keys().ok()?;
            if tx.signature().payload().payload() != expected.signature
                || encode_adaptive(tx.payload()) != expected.payload
            {
                return None;
            }
            // Governance start rows can shift the output proof's leaf index.
            record.output().network_index()
        })?;
        Some((Self { block, schema }, indices))
    }

    /// Require one successful external delivery for every Network input
    /// and every typed output, without room for internal or governance rows.
    pub fn authenticate_complete(
        block: &'a VerifiedSumeragiBlock,
        schema: &'a SelectedStateSchemaV1,
        pin: &Pin<'_>,
        committed: &[CommittedTransaction],
        expected: &[Delivery<'_>],
    ) -> Option<(Self, Vec<u32>)> {
        let (receipt, indices) =
            Self::authenticate_ordered(block, schema, pin, committed, expected)?;
        let execution = block.execution();
        let inputs = execution
            .transaction_input_commitment
            .map_or(0, |c| c.leaf_count().get());
        let outputs = execution
            .transaction_output_commitment
            .map_or(0, |c| c.leaf_count().get());
        let positions = committed
            .iter()
            .map(|record| record.output_proof().leaf_index());
        full_coverage(inputs, outputs, &indices, positions).then_some((receipt, indices))
    }

    /// A complete range may need private access to the state owner.
    /// Keep row originals, adjacent keys and all witnesses private.
    pub fn tables(&self, table: Table, before: &[Page<'_>], after: &[Page<'_>]) -> bool {
        let execution = self.block.execution();
        let schema = self.schema.digest();
        complete(
            &schema,
            execution.parent_world_state_root.as_ref(),
            table,
            before,
        ) && complete(&schema, execution.world_state_root.as_ref(), table, after)
    }

    /// Both projected KRV1 records must appear in the same response.
    /// Callers derive the scoped paths and raw bytes from the audited patch.
    pub fn retirement(&self, patch: [(&StatePath, &Vec<u8>); 2], rows: &KeyedStateRowsV1) -> bool {
        let mut pairs = patch.map(|(path, value)| {
            (
                StateKeyV1 {
                    table: Table::Contract.id().into(),
                    key: encode_adaptive(path),
                },
                encode_adaptive(value),
            )
        });
        pairs.sort_by(|a, b| a.0.cmp(&b.0));
        let [(left, a), (right, b)] = pairs;
        self.selected(&[left, right], rows)
            && rows.rows[0].value.as_ref() == Some(&a)
            && rows.rows[1].value.as_ref() == Some(&b)
    }

    /// Exact post-execution lookups alone make no table completeness claim.
    pub fn selected(&self, expected: &[StateKeyV1], rows: &KeyedStateRowsV1) -> bool {
        rows.verify(self.block, self.schema, expected).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use iroha_allocation::AllocationBudget;
    use iroha_data_model::sumeragi_finality::keyed_state::KeyedStateTreeV1;

    fn position(name: &str) -> StateKeyV1 {
        StateKeyV1 {
            table: Table::Contract.id().into(),
            key: encode_adaptive(&name.parse::<StatePath>().unwrap()),
        }
    }

    #[test]
    fn ordered_delivery_selection() {
        let a = Delivery {
            payload: b"a",
            signature: b"1",
        };
        let b = Delivery {
            payload: b"b",
            signature: b"2",
        };
        let repeated = Delivery {
            payload: b"a",
            signature: b"3",
        };
        let deliveries = [a, b, repeated];
        let selected = &deliveries[..2];
        let input = |index: &u32, _: &Delivery<'_>| Some(*index);
        assert_eq!(ordered_indices(&[], &[], input), Some(vec![]));
        assert_eq!(ordered_indices(&[0, 4], selected, input), Some(vec![0, 4]));
        assert_eq!(ordered_indices(&[0], selected, input), None);
        assert_eq!(ordered_indices(&[0, 4, 5], selected, input), None);
        assert_eq!(ordered_indices(&[4, 0], selected, input), None);
        assert_eq!(ordered_indices(&[4, 4], selected, input), None);
        assert_eq!(ordered_indices(&[0, 4, 5], &deliveries, input), None);
        let matching = |(i, key): &(u32, u8), delivery: &Delivery<'_>| {
            (delivery.payload == [*key]).then_some(*i)
        };
        let records = [(0, b'a'), (4, b'b')];
        assert_eq!(
            ordered_indices(&records, selected, matching),
            Some(vec![0, 4])
        );
        assert_eq!(ordered_indices(&records, &deliveries[1..], matching), None);
        assert_eq!(
            ordered_indices(&[(0, b'a'), (4, b'c')], selected, matching),
            None
        );
    }

    #[test]
    fn complete_delivery_selection() {
        assert!(full_coverage(0, 0, &[], [].into_iter()));
        assert!(!full_coverage(1, 1, &[], [].into_iter()));
        assert!(!full_coverage(0, 1, &[], [].into_iter()));
        assert!(full_coverage(2, 2, &[0, 1], [0, 1].into_iter()));
        assert!(!full_coverage(3, 3, &[0, 1], [0, 1].into_iter()));
        assert!(!full_coverage(2, 3, &[0, 1], [0, 1].into_iter()));
        assert!(!full_coverage(2, 2, &[0, 2], [0, 1].into_iter()));
        assert!(!full_coverage(2, 2, &[0, 1], [1, 2].into_iter()));
        assert!(!full_coverage(2, 2, &[0, 1], [0, 0].into_iter()));
        assert!(!full_coverage(2, 2, &[0], [0, 1].into_iter()));
    }

    #[test]
    fn keyed_state_and_ranges() {
        let schema = [23; 32];
        let budget = AllocationBudget::new(1 << 22);
        let mut tree = KeyedStateTreeV1::new(schema, &budget);
        let a = position("a");
        let b = position("b");
        let c = position("c");
        let v = encode_adaptive(&vec![1u8, 2, 3]);
        let z = encode_adaptive(&Vec::<u8>::new());
        assert_eq!(a.key, [1, 97]);
        assert_eq!(v, [3, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3]);
        assert_eq!(z, [0; 8]);
        tree.replace(&a, Some(&v)).unwrap();
        assert_eq!(
            hex::encode(tree.root()),
            "9ab3751fc78407a383788bd1103ca5e52f3bc84a38aa866aa4199bd12b8fefd3"
        );
        tree.replace(&b, Some(&z)).unwrap();
        let root = tree.root();
        assert_eq!(
            hex::encode(root),
            "41851caa6c5473cd4f7b73e9c62e6be27e772b32b798dc0c2f6908dc0fd01b07"
        );
        let one = tree.prove_range(&a.table, &[], Some(&b.key), 1).unwrap();
        let two = tree.prove_range(&a.table, &b.key, None, 1).unwrap();
        let first = Page {
            proof: &one,
            upper: Some(&b.key),
            originals: &[(&a.key, &v)],
        };
        let last = Page {
            proof: &two,
            upper: None,
            originals: &[(&b.key, &z)],
        };
        let pages = [first, last];
        assert!(complete(&schema, &root, Table::Contract, &pages));
        assert!(!complete(&schema, &root, Table::Assets, &pages));
        assert!(!complete(&schema, &root, Table::Incarnations, &pages));
        assert!(!complete(&schema, &root, Table::Contract, &pages[..1]));
        assert!(!complete(&schema, &root, Table::Contract, &pages[1..]));
        let absent = tree.prove(&c).unwrap();
        assert!(absent.verify(&schema, &root, &c, None));
        assert!(!absent.verify(&schema, &root, &c, Some(&z)));
        tree.replace(&a, None).unwrap();
        assert!(!complete(&schema, &tree.root(), Table::Contract, &pages));
        assert!(!absent.verify(&schema, &tree.root(), &c, None));
    }
}
