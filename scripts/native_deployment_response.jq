    def uint: type == "number" and floor == . and . >= 0;
    def positive_uint: uint and . > 0;
    def nonempty_string: type == "string" and length > 0;
    def decimal_string: type == "string" and test("^(0|[1-9][0-9]*)$");
    def lower_hash: type == "string" and test("^[0-9a-f]{64}$");
    def contract_address: type == "string" and test("^irohac1[a-z0-9]+$");
    def current_hash: type == "string" and test("^hash:[0-9A-F]{64}#[0-9A-F]{4}$");
    def current_hash_body:
      capture("^hash:(?<body>[0-9A-F]{64})#[0-9A-F]{4}$").body | ascii_downcase;
    def fee_kind:
      type == "object"
      and keys == ["kind", "value"]
      and (.kind == "nexus" or .kind == "pipeline_gas")
      and .value == null;
    def fee_component:
      type == "object"
      and keys == ["asset_definition_id", "kind", "max_amount"]
      and (.kind | fee_kind)
      and (.asset_definition_id | nonempty_string)
      and (
        (.max_amount | type) == "string"
        and (.max_amount | test("^(0\\.[0-9]{0,27}[1-9]|[1-9][0-9]{0,153}(\\.[0-9]{0,27}[1-9])?)$"))
        and ((.max_amount | gsub("\\."; "") | length) <= 154)
      );
    def authority_fee_intent:
      type == "object"
      and keys == ["payer", "value"]
      and .payer == "authority"
      and ((.value | type) == "object")
      and (.value | keys) == ["charge_limits", "gas_limit"]
      and ((.value.charge_limits | type) == "array")
      and (.value.charge_limits | length) <= 2
      and all(.value.charge_limits[]; fee_component)
      and (
        [.value.charge_limits[].kind.kind]
        | . == []
          or . == ["nexus"]
          or . == ["pipeline_gas"]
          or . == ["nexus", "pipeline_gas"]
      )
      and (.value.gas_limit | positive_uint);
    def authority_fee_quote:
      type == "object"
      and keys == ["capacities", "components", "decision", "intent", "observation"]
      and (.intent | authority_fee_intent)
      and ((.components | type) == "array")
      and all(.components[]; fee_component)
      and .components == .intent.value.charge_limits
      and .capacities == []
      and ((.observation | type) == "object")
      and (.observation | keys) == ["ledger_time_ms", "next_block_height", "route_dataspace_id"]
      and (.observation.ledger_time_ms | uint)
      and (.observation.next_block_height | positive_uint)
      and (.observation.route_dataspace_id | uint)
      and ((.decision | type) == "object")
      and (.decision | keys) == ["status", "value"]
      and .decision.status == "accepted"
      and ((.decision.value | type) == "object")
      and (.decision.value | keys) == ["debit_source", "program_revision"]
      and .decision.value.program_revision == null
      and ((.decision.value.debit_source | type) == "object")
      and (.decision.value.debit_source | keys) == ["kind", "value"]
      and .decision.value.debit_source.kind == "account"
      and (.decision.value.debit_source.value | nonempty_string);

    def exact($fields): type == "object" and keys == ($fields | sort);
    def applied:
      exact(["hash", "terminal_kind", "block_height", "scope", "resolved_from", "charge"])
      and (.hash | lower_hash)
      and .terminal_kind == "Applied" and .scope == "global" and .resolved_from == "state"
      and (.block_height | positive_uint)
      and (.charge == null or (.charge |
        exact(["gas_used", "fee_asset", "fee_amount"])
        and (.gas_used | uint) and (.fee_asset | nonempty_string)
        and (.fee_amount | type == "string" and test("^[0-9]+(\\.[0-9]+)?$"))));
    .preflight as $plan | .receipt as $receipt |
    exact(["preflight", "receipt", "journal"])
    and (.journal | nonempty_string)
    and (.preflight | exact(["network_id", "chain_id", "authority", "authorization",
      "chain_discriminant", "contract_alias", "contract_address", "dataspace_id", "code_hash",
      "abi_hash", "deploy_nonce", "previous_contract_address", "observed_block_height",
      "observed_block_hash", "fee_quotes", "transaction_hashes"]))
    and (.receipt | exact(["version", "network_id", "chain_id", "chain_discriminant", "authority",
      "contract_alias", "contract_address", "contract_subject_account", "dataspace_id", "code_hash",
      "abi_hash", "commit", "stages", "readback_block_height", "readback_block_hash", "stored_artifact_matches"]))
    and .receipt.version == 1
    and (.preflight | (.network_id | current_hash) and (.chain_id | nonempty_string)
      and (.authority | nonempty_string) and (.chain_discriminant | positive_uint and . <= 65535)
      and (.contract_alias | nonempty_string) and (.contract_address | contract_address)
      and (.dataspace_id | uint) and (.code_hash | current_hash) and (.abi_hash | current_hash)
      and (.deploy_nonce | uint) and (.observed_block_height | positive_uint)
      and (.observed_block_hash | lower_hash)
      and (.previous_contract_address == null or (.previous_contract_address | contract_address))
      and (.authorization | exact(["account_exists", "manage_alias_permission"])
        and .account_exists == true
        and (.manage_alias_permission | exact(["name", "payload"])
          and .name == "CanManageAccountAlias" and (.payload | type == "object")))
      and (.fee_quotes | type == "array" and length > 0 and all(.[]; authority_fee_quote
        and .decision.value.debit_source.value == $plan.authority
        and .observation.route_dataspace_id == $plan.dataspace_id))
      and (.transaction_hashes | type == "array" and length > 0 and all(.[]; lower_hash))
      and (.fee_quotes | length) == (.transaction_hashes | length))
    and all(["network_id", "chain_id", "chain_discriminant", "authority", "contract_alias",
        "contract_address", "dataspace_id", "code_hash", "abi_hash"][]; $receipt[.] == $plan[.])
    and ($receipt.contract_subject_account | nonempty_string)
    and ($receipt.commit | applied)
    and ($receipt.stages | type == "array" and length > 0 and all(.[]; applied))
    and $receipt.stages[-1] == $receipt.commit
    and [$receipt.stages[].hash] == $plan.transaction_hashes
    and ($receipt.readback_block_height | positive_uint)
    and $receipt.readback_block_height >= $receipt.commit.block_height
    and ($receipt.readback_block_hash | lower_hash)
    and $receipt.stored_artifact_matches == true
