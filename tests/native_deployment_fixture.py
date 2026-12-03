"""Current native deployment evidence for offline wrapper regression tests."""
import argparse
import json

NETWORK = 'hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0'


def hash_literal(raw):
    body = raw.upper()
    crc = 0xFFFF
    for byte in f'hash:{body}'.encode('ascii'):
        crc ^= byte << 8
        for _ in range(8):
            crc = ((crc << 1) ^ 0x1021) & 0xFFFF if crc & 0x8000 else (crc << 1) & 0xFFFF
    return f'hash:{body}#{crc:04X}'


def response(chain='fixture-chain', authority='fixture-authority',
             alias='job_queue::automation.universal', address='irohac1fixtureaddress', nonce=33,
             code_hash='09a578bdd3829d57fe6bf92e3e477641e84b508978aef724615fddc1d26ade03',
             abi_hash='b' * 64):
    identity = dict(network_id=NETWORK, chain_id=chain, authority=authority, chain_discriminant=369,
                    contract_alias=alias, contract_address=address, dataspace_id=0,
                    code_hash=hash_literal(code_hash), abi_hash=hash_literal(abi_hash))
    stages = [dict(hash=c * 64, terminal_kind='Applied', block_height=i + 2, scope='global',
                   resolved_from='state', charge=None) for i, c in enumerate('abd')]
    quote = dict(intent=dict(payer='authority', value=dict(charge_limits=[], gas_limit=2000000)),
                 observation=dict(ledger_time_ms=1000, next_block_height=2, route_dataspace_id=0),
                 components=[], capacities=[], decision=dict(status='accepted', value=dict(
                     debit_source=dict(kind='account', value=authority), program_revision=None)))
    preflight = dict(identity, authorization=dict(account_exists=True, manage_alias_permission=dict(
        name='CanManageAccountAlias', payload=dict(scope=dict(scope='domain', value=alias.split('::')[1])))),
        deploy_nonce=nonce, previous_contract_address=None, observed_block_height=1,
        observed_block_hash='f' * 64, fee_quotes=[quote] * 3, transaction_hashes=[s['hash'] for s in stages])
    receipt = dict(identity, version=1, contract_subject_account='fixture-subject', commit=stages[-1],
                   stages=stages, readback_block_height=4, readback_block_hash='e' * 64,
                   stored_artifact_matches=True)
    return dict(preflight=preflight, receipt=receipt, journal='tmp/contract-deploy-journals/fixture')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('chain', 'authority', 'alias', 'address', 'code-hash', 'abi-hash'):
        parser.add_argument('--' + name, default=argparse.SUPPRESS)
    parser.add_argument('--nonce', type=int, default=argparse.SUPPRESS)
    print(json.dumps(response(**vars(parser.parse_args()))))
