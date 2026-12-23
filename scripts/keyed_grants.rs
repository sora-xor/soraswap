// SPDX-License-Identifier: Apache-2.0
//! Historical contract identities and entrypoint grants for a trusted offline reader.
//! Supply the actual ordered internal frames and historical state independently.
//! A block's two endpoint roots cannot establish intermediate grants or bindings.
//! The signed caller, entrypoint caller and leaf subject can all differ.
//! Require global routing and an exact leaf grant for each signed caller debit.
//! Bound the input sizes and keep all captured permissions and proofs private.
use super::{
    Delivery, Pin, Receipt,
    effects::{Call, Source},
    purposes::{Ordinary, Plan, verify_call},
};
use iroha_crypto::{Hash, PublicKey};
use iroha_data_model::{
    Identifiable, NetworkId,
    account::AccountId,
    asset::{AssetBalancePolicy, AssetBalanceScope, AssetDefinition, AssetId, Mintable},
    block::proofs::fastpq_authority_digest_v1,
    ivm_c10::ContractManifestC10V1,
    permission::{Permission, Permissions},
    query::CommittedTransaction,
    role::{Role, RoleIdWithOwner},
    smart_contract::{
        ContractAddress, ContractAlias, ContractDeploymentOriginV1, ContractLifecycleControlV1,
        contract_code_hash,
        manifest::{
            ContractPermissionScopeV1, EntryPointKind, EntrypointAuthorizationV1,
            validate_contract_permission_table,
        },
    },
    transaction::{Executable, TransactionEntrypoint, executable::ContractInvocation},
};
use iroha_model_base::{name::Name, topology::DataSpaceId};
use norito::{codec::encode_adaptive, core::DecodeBudgetContext};

/// The immutable address inputs. A code upgrade need not change these.
pub struct Deployment {
    pub deployer: AccountId,
    pub space: DataSpaceId,
    pub nonce: u64,
}

pub struct Subject {
    pub address: ContractAddress,
    pub identifier: Vec<u8>,
    pub account: Vec<u8>,
    pub digest: Vec<u8>,
}

impl Deployment {
    pub fn derive(&self, network: &NetworkId) -> Option<Subject> {
        let address =
            ContractAddress::derive(network, &self.deployer, self.nonce, self.space).ok()?;
        let account = address.subject_id();
        Some(Subject {
            address,
            identifier: account.to_account_address().ok()?.canonical_bytes().ok()?,
            account: encode_adaptive(&account),
            digest: encode_adaptive(&fastpq_authority_digest_v1(&account)),
        })
    }
}

/// Authenticated account and its complete direct and assigned-role permissions
/// at a particular execution step. The reader verifies role membership separately.
#[derive(Clone, Copy)]
pub struct Access<'a> {
    pub account: &'a AccountId,
    pub direct: &'a Permissions,
    pub roles: &'a [(RoleIdWithOwner, Role)],
}

#[derive(norito::derive::JsonDeserialize, norito::derive::JsonSerialize)]
#[norito(deny_unknown_fields)]
struct InstanceGrant {
    contract: ContractAddress,
    permission: Name,
}

#[derive(norito::derive::JsonSerialize)]
struct Debit {
    asset: AssetId,
}

impl Access<'_> {
    fn assigned(&self) -> bool {
        self.roles
            .iter()
            .all(|(link, role)| &link.account == self.account && link.id == role.id)
    }

    fn entry(
        &self,
        address: &ContractAddress,
        rule: &EntrypointAuthorizationV1,
        manifest: &ContractManifestC10V1,
    ) -> Option<()> {
        if !self.assigned() {
            return None;
        }
        let tokens = self
            .direct
            .iter()
            .chain(self.roles.iter().flat_map(|(_, r)| r.permissions.iter()));
        match rule {
            EntrypointAuthorizationV1::Anyone => Some(()),
            EntrypointAuthorizationV1::RuntimeLifecycle => None,
            EntrypointAuthorizationV1::Permission(name) => {
                let declaration = manifest.permissions.iter().find(|d| &d.name == name)?;
                match &declaration.scope {
                    ContractPermissionScopeV1::Instance => {
                        for token in tokens.filter(|t| t.name() == "CanUseContractPermission") {
                            // Refuse an unreadable candidate, including a local decode deferral.
                            let value: InstanceGrant =
                                norito::json::from_str(token.payload().get()).ok()?;
                            if &value.contract == address && &value.permission == name {
                                return Some(());
                            }
                        }
                        None
                    }
                    // Current C10 selectors require an exact instance declaration.
                    ContractPermissionScopeV1::Chain { .. } => None,
                }
            }
        }
    }

    /// Exact asset permission held by this subject. The principal path
    /// requires this even if native ownership or broader grants would suffice.
    pub fn exact_debit(&self, subject: &AccountId, op: &Ordinary) -> bool {
        let (name, asset) = match op {
            Ordinary::Direct(leg) => ("CanTransferAsset", &leg.source),
            Ordinary::Burn(id, _) => ("CanBurnAsset", id),
            _ => return false,
        };
        let Ok(value) = norito::json::to_value(&Debit {
            asset: asset.clone(),
        }) else {
            return false;
        };
        let required = Permission::new(name.into(), value);
        self.account == subject
            && self.assigned()
            && (self.direct.contains(&required)
                || self
                    .roles
                    .iter()
                    .any(|(_, r)| r.permissions.contains(&required)))
    }
}

/// Alias record in historical registry order, including lease metadata.
#[derive(Clone, PartialEq, Eq)]
pub struct Alias {
    pub alias: ContractAlias,
    pub expiry: Option<u64>,
    pub grace: Option<u64>,
    pub bound: u64,
}

/// A private projection of the live C10 registration. The trusted state
/// reader supplies an existing subject account, the unique registered C10
/// manifest and profile, the reverse binding and all forward aliases for
/// this address, and the effective caller's access at this instant.
#[derive(Clone, Copy)]
pub struct Live<'a> {
    pub address: &'a ContractAddress,
    pub subject: &'a AccountId,
    pub code: Hash,
    pub lifecycle: &'a ContractLifecycleControlV1,
    pub manifest: &'a ContractManifestC10V1,
    pub reverse: Option<&'a Alias>,
    pub forward: &'a [ContractAlias],
    pub caller: Access<'a>,
}

/// Independent artifact and publisher selection plus observations from
/// dispatch, immediately before apply and immediately after apply.
#[derive(Clone, Copy)]
pub struct Frame<'a> {
    pub deployment: &'a Deployment,
    pub selector: &'a str,
    pub artifact: &'a [u8],
    pub abi: Hash,
    pub publisher: &'a PublicKey,
    pub dispatch: Live<'a>,
    pub before: Live<'a>,
    pub after: Live<'a>,
}

pub struct Grant {
    pub subject: Subject,
    pub caller: Vec<u8>,
    pub code: Hash,
    pub revision: u64,
    pub entrypoint: String,
    pub authorization: EntrypointAuthorizationV1,
}

pub struct Review<'a> {
    pub budget: &'a DecodeBudgetContext,
    pub max_manifest_bytes: usize,
    /// Independently selected protected accounts. The signed root caller
    /// is always guarded, even if this set is empty.
    pub protected: &'a [AccountId],
}

impl Review<'_> {
    fn grant(
        &self,
        network: &NetworkId,
        height: u64,
        sender: &AccountId,
        f: &Frame<'_>,
    ) -> Option<Grant> {
        let subject = f.deployment.derive(network)?;
        let code = contract_code_hash(f.artifact);
        let manifest = f.dispatch.manifest;
        let provenance = manifest.provenance.as_ref()?;
        if manifest.code_hash != Some(code)
            || manifest.abi_hash != Some(f.abi)
            || &provenance.signer != f.publisher
            || !validate_contract_permission_table(&manifest.permissions)
            || f.selector.is_empty()
            || f.selector.trim() != f.selector
        {
            return None;
        }
        let bytes = manifest
            .signature_payload_bytes(self.budget, self.max_manifest_bytes)
            .ok()?;
        provenance.signature.verify(f.publisher, &bytes).ok()?;
        let mut candidates = manifest
            .entrypoints
            .as_ref()?
            .iter()
            .filter(|e| e.name == f.selector);
        let entry = candidates.next()?;
        if candidates.next().is_some()
            || entry.kind != EntryPointKind::Kotoage
            || !entry
                .authorization
                .is_valid_for(entry.kind, &manifest.permissions)
        {
            return None;
        }
        let revision = f.dispatch.lifecycle.revision;
        if let ContractDeploymentOriginV1::Direct(origin) = &f.dispatch.lifecycle.origin
            && origin.deployer != f.deployment.deployer
        {
            return None;
        }
        for live in [f.dispatch, f.before, f.after] {
            live.lifecycle.validate().ok()?;
            if live.address != &subject.address
                || live.subject != &subject.address.subject_id()
                || live.code != code
                || live.lifecycle.active_code_hash != Some(code)
                || live.lifecycle != f.dispatch.lifecycle
                || live.lifecycle.is_held_at(height)
                || live.manifest != manifest
                || live.caller.account != sender
                || live.reverse != f.dispatch.reverse
            {
                return None;
            }
            match (live.reverse, live.forward) {
                (None, []) => {}
                (Some(binding), [alias]) if &binding.alias == alias => {}
                _ => return None,
            }
            live.caller
                .entry(live.address, &entry.authorization, manifest)?;
        }
        Some(Grant {
            subject,
            caller: encode_adaptive(sender),
            code,
            revision,
            entrypoint: f.selector.into(),
            authorization: entry.authorization.clone(),
        })
    }

    fn path(
        &self,
        network: &NetworkId,
        height: u64,
        signer: &AccountId,
        invocation: &ContractInvocation,
        frames: &[Frame<'_>],
    ) -> Option<Vec<Grant>> {
        let root = frames.first()?;
        if root.dispatch.address != &invocation.contract_address
            || root.dispatch.code != invocation.expected_code_hash
            || root.selector != invocation.entrypoint
        {
            return None;
        }
        let mut sender = signer;
        let mut grants = Vec::with_capacity(frames.len());
        for frame in frames {
            if grants
                .iter()
                .any(|g: &Grant| &g.subject.address == frame.dispatch.address)
            {
                return None;
            }
            grants.push(self.grant(network, height, sender, frame)?);
            sender = frame.dispatch.subject;
        }
        Some(grants)
    }
}

/// One principal host operation, including registrations without a D7 effect.
pub struct Step<'a> {
    pub frames: &'a [Frame<'a>],
    pub operation: Operation<'a>,
}

pub enum Operation<'a> {
    /// The independently approved operation plus the actual definition and
    /// executing subject's permissions immediately before this operation.
    Payment {
        op: &'a Ordinary,
        definition: &'a AssetDefinition,
        actor_before: Access<'a>,
    },
    Registration(&'a AssetDefinition),
}

impl Operation<'_> {
    fn allowed(&self, signer: &AccountId, protected: &[AccountId], leaf: &Grant) -> bool {
        let actor = leaf.subject.address.subject_id();
        let asset_ops = matches!(&leaf.authorization,
            EntrypointAuthorizationV1::Permission(name) if name.as_ref() == "AssetOps");
        match self {
            Self::Registration(definition) => {
                asset_ops
                    && definition.owned_by() == &actor
                    && definition.balance_scope_policy() == AssetBalancePolicy::Global
                    && definition.mintable() == Mintable::Once
                    && definition.total_quantity().is_zero()
            }
            Self::Payment {
                op,
                definition,
                actor_before,
            } => {
                if actor_before.account != &actor
                    || definition.balance_scope_policy() != AssetBalancePolicy::Global
                {
                    return false;
                }
                let global = |id: &AssetId| {
                    id.definition() == definition.id() && id.scope() == &AssetBalanceScope::Global
                };
                let source = match op {
                    Ordinary::Direct(leg) if global(&leg.source) && global(&leg.destination) => {
                        &leg.source
                    }
                    Ordinary::Burn(id, _) if asset_ops && global(id) => id,
                    Ordinary::Mint(id, _) => return asset_ops && global(id),
                    _ => return false,
                };
                // Self-transfers also debit the gross amount before crediting.
                if source.account() == signer {
                    actor_before.exact_debit(&actor, op)
                } else {
                    !protected.contains(source.account())
                }
            }
        }
    }
}

pub struct Approved {
    pub call: Call,
    pub paths: Vec<Vec<Grant>>,
}

impl Receipt<'_> {
    /// Require one direct signed deployed-contract invocation per successful
    /// transaction. Each supplied path starts at that invocation. Nested path
    /// provenance and all state observations must come from the trusted reader.
    /// A debit from the signed caller, including a self-transfer, always
    /// needs the exact global asset grant on the executing subject before
    /// apply. No other protected account may fund a principal debit.
    /// Registration and supply changes require instance AssetOps on the leaf.
    /// Check the registration inventory, wider handler permissions, frame labels,
    /// spending limits, principal journal and event/state arithmetic separately.
    pub fn contract_grants(
        &self,
        pin: &Pin<'_>,
        committed: &[CommittedTransaction],
        expected: &[Delivery<'_>],
        source: Source<'_>,
        review: &Review<'_>,
        traces: &[&[Step<'_>]],
    ) -> Option<Vec<Approved>> {
        let calls = self.quantity_effects(pin, committed, expected, source)?;
        if calls.len() != traces.len() || committed.len() != traces.len() {
            return None;
        }
        calls
            .into_iter()
            .zip(committed)
            .zip(traces)
            .map(|((call, tx), steps)| {
                let TransactionEntrypoint::External(signed) = tx.entrypoint() else {
                    return None;
                };
                let Executable::ContractCall(invocation) = signed.instructions() else {
                    return None;
                };
                let first = steps.first()?.frames.first()?.dispatch;
                let mut paths = Vec::with_capacity(steps.len());
                let mut plans = Vec::new();
                for step in *steps {
                    let root = step.frames.first()?.dispatch;
                    if first.lifecycle.revision != root.lifecycle.revision
                        || first.reverse != root.reverse
                        || first.manifest != root.manifest
                    {
                        return None;
                    }
                    let path = review.path(
                        pin.network,
                        pin.height,
                        signed.authority(),
                        invocation,
                        step.frames,
                    )?;
                    let leaf = path.last()?;
                    if !step
                        .operation
                        .allowed(signed.authority(), review.protected, leaf)
                    {
                        return None;
                    }
                    if let Operation::Payment { op, .. } = step.operation {
                        plans.push(Plan::contract(&leaf.subject.address, op.clone()));
                    }
                    paths.push(path);
                }
                verify_call(&call, &plans)?;
                Some(Approved { call, paths })
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::super::purposes::Leg;
    use super::*;
    use iroha_allocation::AllocationBudget;
    use iroha_crypto::{Algorithm, HashOf, KeyPair};
    use iroha_data_model::{
        Registrable,
        asset::AssetDefinitionId,
        ivm_c10::EntrypointDescriptorC10V1,
        smart_contract::{ContractEmergencyHoldV1, manifest::ContractPermissionDescriptorV1},
    };
    use norito::core::DecodeLimits;

    fn deployment() -> (NetworkId, Deployment) {
        let network = NetworkId::from_genesis_hash(HashOf::from_untyped_unchecked(Hash::new(
            b"synthetic genesis",
        )));
        let mut point = [0x66; 32];
        point[0] = 0x58;
        let deployer = AccountId::new(PublicKey::from_bytes(Algorithm::Ed25519, &point).unwrap());
        (
            network,
            Deployment {
                deployer,
                space: DataSpaceId::new(4),
                nonce: 7,
            },
        )
    }

    #[test]
    fn grant_vectors() {
        let (network, input) = deployment();
        let subject = input.derive(&network).unwrap();
        let deployer = input
            .deployer
            .to_account_address()
            .unwrap()
            .canonical_bytes()
            .unwrap();
        println!();
        for (key, bytes) in [
            ("network", network.as_bytes().as_slice()),
            ("deployer", deployer.as_slice()),
            ("space", &input.space.as_u64().to_be_bytes()),
            ("nonce", &input.nonce.to_be_bytes()),
            ("address", subject.address.as_str().as_bytes()),
            ("identifier", &subject.identifier),
            ("account", &subject.account),
            ("digest", &subject.digest),
        ] {
            println!("grant.{key}={}", hex::encode(bytes));
        }
    }

    fn token(address: &ContractAddress, name: &str) -> Permission {
        Permission::new(
            "CanUseContractPermission".into(),
            norito::json::to_value(&InstanceGrant {
                contract: address.clone(),
                permission: name.parse().unwrap(),
            })
            .unwrap(),
        )
    }

    fn manifest(code: Hash) -> ContractManifestC10V1 {
        let name: Name = "AssetOps".parse().unwrap();
        let entry = EntrypointDescriptorC10V1 {
            name: "pay".into(),
            kind: EntryPointKind::Kotoage,
            params: vec![],
            argument_schema: None,
            return_type: Some("()".into()),
            return_schema: None,
            authorization: EntrypointAuthorizationV1::Permission(name.clone()),
            read_keys: vec![],
            write_keys: vec![],
            access_hints_complete: None,
            access_hints_skipped: vec![],
            triggers: vec![],
        };
        ContractManifestC10V1 {
            seiyaku_name: Some("Fixture".into()),
            code_hash: Some(code),
            abi_hash: Some(Hash::new(b"fixture abi")),
            compiler_fingerprint: None,
            features_bitmap: Some(0),
            access_set_hints: None,
            permissions: vec![ContractPermissionDescriptorV1 {
                name,
                scope: ContractPermissionScopeV1::Instance,
            }],
            events: vec![],
            entrypoints: Some(vec![entry]),
            states: None,
            error_types: None,
            enum_types: vec![],
            error_messages: None,
            kotoba: None,
            provenance: None,
        }
    }

    #[test]
    fn historical_chain() {
        let owner = AllocationBudget::new(1 << 24);
        let budget = DecodeBudgetContext::try_new_owned(
            DecodeLimits::new(65536, 65536, 65536, 1 << 23, 256),
            &owner,
        )
        .unwrap();
        let review = Review {
            budget: &budget,
            max_manifest_bytes: 65536,
            protected: &[],
        };
        let (network, outer) = deployment();
        let (_, mut inner) = deployment();
        inner.nonce += 1;
        let root = outer.derive(&network).unwrap().address;
        let child = inner.derive(&network).unwrap().address;
        let artifact = b"synthetic code image";
        let code = contract_code_hash(artifact);
        let publisher = KeyPair::try_random().unwrap();
        let manifest = manifest(code)
            .try_signed(&budget, 65536, &publisher)
            .unwrap();
        let invoke = ContractInvocation::new(root.clone(), code, "pay".into(), None);
        let mut life = ContractLifecycleControlV1::direct(outer.deployer.clone());
        life.active_code_hash = Some(code);
        life.retained_code_hash = Some(code);
        let sender = &outer.deployer;
        let first = root.subject_id();
        let second = child.subject_id();
        let direct = Permissions::from([token(&root, "AssetOps")]);
        let current = Live {
            address: &root,
            subject: &first,
            code,
            lifecycle: &life,
            manifest: &manifest,
            reverse: None,
            forward: &[],
            caller: Access {
                account: sender,
                direct: &direct,
                roles: &[],
            },
        };
        let parent = Frame {
            deployment: &outer,
            selector: "pay",
            artifact,
            abi: manifest.abi_hash.unwrap(),
            publisher: publisher.public_key(),
            dispatch: current,
            before: current,
            after: current,
        };
        let role = Role {
            id: "fixture".parse().unwrap(),
            permissions: Permissions::from([token(&child, "AssetOps")]),
            permission_epochs: Default::default(),
        };
        let assigned = [(
            RoleIdWithOwner {
                account: first.clone(),
                id: role.id.clone(),
            },
            role,
        )];
        let empty = Permissions::new();
        let nested = Live {
            address: &child,
            subject: &second,
            caller: Access {
                account: &first,
                direct: &empty,
                roles: &assigned,
            },
            ..current
        };
        let leaf = Frame {
            deployment: &inner,
            dispatch: nested,
            before: nested,
            after: nested,
            ..parent
        };
        let verify = |path: &[Frame<'_>]| review.path(&network, 10, sender, &invoke, path);
        let grants = verify(&[parent, leaf]).unwrap();
        assert_eq!(grants[0].caller, encode_adaptive(sender));
        assert_eq!(grants[1].caller, grants[0].subject.account);
        assert_eq!(grants[1].subject.account, encode_adaptive(&second));
        check_child_debits(sender, &first, &grants[1]);
        assert!(verify(&[]).is_none());
        assert!(verify(&[leaf]).is_none());
        assert!(verify(&[parent, parent]).is_none());
        let mut bad = leaf;
        bad.before.caller.account = sender;
        assert!(verify(&[parent, bad]).is_none());
        let mut bad = leaf;
        bad.after.caller.roles = &[];
        assert!(verify(&[parent, bad]).is_none());
        let mut wrong_role = assigned.clone();
        wrong_role[0].0.account = sender.clone();
        let mut bad = leaf;
        bad.before.caller.roles = &wrong_role;
        assert!(verify(&[parent, bad]).is_none());
        let mut bad = parent;
        bad.dispatch.subject = sender;
        assert!(verify(&[bad]).is_none());
        let mut bad = parent;
        bad.artifact = b"replacement";
        assert!(verify(&[bad]).is_none());
        let mut changed = manifest.clone();
        changed.entrypoints.as_mut().unwrap()[0].authorization = EntrypointAuthorizationV1::Anyone;
        let replaced = Live {
            manifest: &changed,
            ..current
        };
        assert!(
            verify(&[Frame {
                dispatch: replaced,
                before: replaced,
                after: replaced,
                ..parent
            }])
            .is_none()
        );
        let mut stale = life.clone();
        stale.revision += 1;
        let mut bad = parent;
        bad.before.lifecycle = &stale;
        assert!(verify(&[bad]).is_none());
        let mut hold = life.clone();
        hold.emergency_hold = Some(ContractEmergencyHoldV1 {
            incident_digest: [1; 32],
            proposal_content_id: [2; 32],
            governance_attempt_id: [3; 32],
            reason: "fixture".into(),
            imposed_at_height: 9,
            expires_at_height: 11,
        });
        let held = Live {
            lifecycle: &hold,
            ..current
        };
        let blocked = Frame {
            dispatch: held,
            before: held,
            after: held,
            ..parent
        };
        assert!(verify(&[blocked]).is_none());
        assert!(
            review
                .path(&network, 11, sender, &invoke, &[blocked])
                .is_some()
        );
        for wrong in [token(&child, "AssetOps"), token(&root, "Admin")] {
            let tokens = Permissions::from([wrong]);
            let mut bad = parent;
            bad.dispatch.caller.direct = &tokens;
            assert!(verify(&[bad]).is_none());
        }
        let mut imported = manifest.clone();
        imported.permissions[0].scope = ContractPermissionScopeV1::Chain {
            permission_name: "AssetOps".parse().unwrap(),
        };
        let chain = Permissions::from([Permission::new(
            "AssetOps".into(),
            norito::json::Value::Null,
        )]);
        let access = Access {
            direct: &chain,
            ..current.caller
        };
        assert!(
            access
                .entry(&root, &grants[0].authorization, &imported)
                .is_none()
        );
    }

    fn definition_id() -> AssetDefinitionId {
        let mut uuid = [0x22; 16];
        uuid[6] = 0x42;
        uuid[8] = 0x82;
        AssetDefinitionId::from_uuid_bytes(uuid).unwrap()
    }

    fn debit(name: &str, id: &AssetId) -> Permission {
        Permission::new(
            name.into(),
            norito::json::to_value(&Debit { asset: id.clone() }).unwrap(),
        )
    }

    // The signed root caller, immediate parent and active child are distinct.
    fn check_child_debits(sender: &AccountId, parent: &AccountId, child: &Grant) {
        let actor = child.subject.address.subject_id();
        let definition =
            AssetDefinition::numeric(definition_id(), "vector", AssetBalancePolicy::Global, None)
                .build(&actor);
        let id = AssetId::new(definition.id().clone(), sender.clone());
        let payment = Ordinary::Direct(Leg {
            source: id.clone(),
            destination: id.clone(),
            amount: 1u32.into(),
        });
        let burn = Ordinary::Burn(id.clone(), 1u32.into());
        let check = |op: &Ordinary, actor_before: Access<'_>| {
            Operation::Payment {
                op,
                definition: &definition,
                actor_before,
            }
            .allowed(sender, &[], child)
        };
        let exact = debit("CanTransferAsset", &id);
        let tokens = Permissions::from([exact.clone()]);
        let actor_access = Access {
            account: &actor,
            direct: &tokens,
            roles: &[],
        };
        assert!(check(&payment, actor_access));
        assert!(!check(&burn, actor_access));
        let empty = Permissions::new();
        let other = AssetId::new(definition.id().clone(), parent.clone());
        let wrong = Permissions::from([
            debit("CanTransferAsset", &other),
            debit("CanBurnAsset", &other),
        ]);
        for direct in [&empty, &wrong] {
            let access = Access {
                direct,
                ..actor_access
            };
            assert!(!check(&payment, access));
            assert!(!check(&burn, access));
        }
        for account in [parent, sender] {
            assert!(!check(
                &payment,
                Access {
                    account,
                    ..actor_access
                }
            ));
        }
        let role = Role {
            id: "debit".parse().unwrap(),
            permissions: Permissions::from([exact, debit("CanBurnAsset", &id)]),
            permission_epochs: Default::default(),
        };
        let mut assigned = [(
            RoleIdWithOwner {
                account: actor.clone(),
                id: role.id.clone(),
            },
            role,
        )];
        let via_role = Access {
            account: &actor,
            direct: &empty,
            roles: &assigned,
        };
        assert!(check(&payment, via_role));
        assert!(check(&burn, via_role));
        assigned[0].0.account = parent.clone();
        assert!(!check(
            &payment,
            Access {
                account: &actor,
                direct: &empty,
                roles: &assigned
            }
        ));
    }

    #[test]
    fn principal_limits() {
        let (network, deployment) = deployment();
        let subject = deployment.derive(&network).unwrap();
        let actor = subject.address.subject_id();
        let sender = &deployment.deployer;
        let mut leaf = Grant {
            subject,
            caller: encode_adaptive(sender),
            code: Hash::new(b"synthetic code image"),
            revision: 1,
            entrypoint: "pay".into(),
            authorization: EntrypointAuthorizationV1::Permission("AssetOps".parse().unwrap()),
        };
        let build = |policy| {
            AssetDefinition::numeric(definition_id(), "vector", policy, None)
                .mintable_once()
                .build(&actor)
        };
        let definition = build(AssetBalancePolicy::Global);
        let scoped = build(AssetBalancePolicy::DataspaceRestricted);
        let valid = Operation::Registration(&definition);
        assert!(valid.allowed(sender, &[], &leaf));
        assert!(!Operation::Registration(&scoped).allowed(sender, &[], &leaf));
        let id = AssetId::new(definition_id(), actor.clone());
        let recipient = AssetId::new(definition_id(), sender.clone());
        let local = AssetId::with_scope(
            definition_id(),
            sender.clone(),
            AssetBalanceScope::Dataspace(deployment.space),
        );
        let direct = |destination| {
            Ordinary::Direct(Leg {
                source: id.clone(),
                destination,
                amount: 1u32.into(),
            })
        };
        let burn = Ordinary::Burn(id.clone(), 1u32.into());
        let mint = Ordinary::Mint(recipient.clone(), 1u32.into());
        let empty = Permissions::new();
        let actor_before = Access {
            account: &actor,
            direct: &empty,
            roles: &[],
        };
        let check =
            |op: &Ordinary, definition: &AssetDefinition, protected: &[AccountId], leaf: &Grant| {
                Operation::Payment {
                    op,
                    definition,
                    actor_before,
                }
                .allowed(sender, protected, leaf)
            };
        for op in [&direct(recipient.clone()), &burn] {
            assert!(check(op, &definition, &[], &leaf));
            assert!(!check(op, &definition, std::slice::from_ref(&actor), &leaf));
            assert!(!check(op, &scoped, &[], &leaf));
        }
        assert!(check(&mint, &definition, &[], &leaf));
        assert!(!check(&direct(local), &definition, &[], &leaf));
        leaf.authorization = EntrypointAuthorizationV1::Anyone;
        assert!(check(&direct(recipient), &definition, &[], &leaf));
        assert!(!check(&mint, &definition, &[], &leaf));
        assert!(!check(&burn, &definition, &[], &leaf));
        assert!(!valid.allowed(sender, &[], &leaf));
    }

    #[test]
    fn exact_debit_tokens() {
        let (network, deployment) = deployment();
        let subject = deployment.derive(&network).unwrap().address.subject_id();
        let definition = definition_id();
        let scoped = AssetId::with_scope(
            definition.clone(),
            deployment.deployer.clone(),
            AssetBalanceScope::Dataspace(deployment.space),
        );
        let global = AssetId::with_scope(
            definition,
            deployment.deployer.clone(),
            AssetBalanceScope::Global,
        );
        let tokens = Permissions::from([debit("CanBurnAsset", &scoped)]);
        let access = Access {
            account: &subject,
            direct: &tokens,
            roles: &[],
        };
        assert!(access.exact_debit(&subject, &Ordinary::Burn(scoped.clone(), 1u32.into())));
        assert!(!access.exact_debit(&subject, &Ordinary::Burn(global.clone(), 1u32.into())));
        let tokens = Permissions::from([debit("CanTransferAsset", &scoped)]);
        let transfer = Ordinary::Direct(Leg {
            source: scoped,
            destination: global,
            amount: 1u32.into(),
        });
        assert!(!access.exact_debit(&subject, &transfer));
        let allowed = Access {
            direct: &tokens,
            ..access
        };
        assert!(allowed.exact_debit(&subject, &transfer));
        assert!(!allowed.exact_debit(&deployment.deployer, &transfer));
    }
}
