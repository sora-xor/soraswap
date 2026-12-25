# SPDX-License-Identifier: Apache-2.0
"""Source drift controls and executable examples for the config-set handoff."""

import json
from pathlib import Path
import subprocess
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_publisher_token as proof


class PublisherProjection(unittest.TestCase):
    def test_token_route_drift(self):
        root = subprocess.check_output(
            ["zsh", "-c", 'source scripts/common.sh; print -r -- "$SORASWAP_IROHA_ROOT"'],
            cwd=ROOT, text=True,
        )
        sources = proof.sources(Path(root.strip()))
        proof.check(*sources)
        for i, before, after in [
            (0, 'unsetopt xtrace allexport', 'setopt xtrace allexport'),
            (0, 'unset SORASWAP_TORII_API_TOKEN', 'export SORASWAP_TORII_API_TOKEN'),
            (0, 'unset api_token_value config_set_output_raw', 'unset config_set_output_raw'),
            (0, 'builtin printf', 'command printf'),
            (0, '--api-token-file "$api_token_file"', '--api-token "$api_token_value"'),
            (0, '[[ -n "$api_token_file" ]] || exit 1', 'true'),
            (0, 'clean "$config" "$api_token_file"', 'clean "$config"'),
            (0, 'api_token_file=""', 'api_token_file="other"'),
            (1, 'write-secret --family "$family"', 'write-secret --family "other"'),
            (1, 'iroha_cli --machine --output-format json', 'iroha_cli --machine'),
            (2, 'conflicts_with = "api_token"', 'hide = true'),
            (2, 'MAX_API_TOKEN_FILE_BYTES: usize = 65_536', 'MAX_API_TOKEN_FILE_BYTES: usize = 2'),
            (2, 'iroha_fs::read_private(path, MAX_API_TOKEN_FILE_BYTES)', 'std::fs::read(path)'),
            (2, 'token.iter().all(u8::is_ascii_graphic)', 'true'),
            (2, 'run(Some(token)).map_err', 'run(None).map_err'),
            (2, 'map_err(|error| redact_api_token(error, token))', 'map_err(|error| error)'),
            (2, 'Some(_) => hide_config_value(&error)', 'Some(_) => error'),
            (2, 'None => eyre!("{failure}"),', 'None => eyre!("{failure}: {error}"),'),
            (2, 'struct UnconfirmedTransaction(Hash);', 'struct UnconfirmedTransaction(String);'),
            (2, 'self.api_token_file.as_deref()', 'None'),
            (2, 'request.header("x-api-token", token)', 'request.header("other", token)'),
            (2, '.redirect(reqwest::redirect::Policy::none())', ''),
            (2, 'submit_soracloud_draft_transaction(torii_url, timeout_secs, instructions)',
             'submit_soracloud_draft_transaction(torii_url, timeout_secs, api_token)'),
            (3, '["--api-token-file", path]', '["--api-token", path]'),
            (3, 'raw.length ≤ 65536', 'raw.length ≤ 65537'),
            (3, 'files := [token]', 'files := []'),
            (3, 'else read.bind parse', 'else read'),
            (4, '${0:A:h}', '$(dirname "$0")'),
            (5, 'v1/soracloud/service/config/set', 'v1/soracloud/service/secret/set'),
        ]:
            with self.subTest(source=i, before=before):
                mutated = list(sources)
                self.assertIn(before, mutated[i])
                mutated[i] = mutated[i].replace(before, after)
                with self.assertRaises(ValueError):
                    proof.check(*mutated)

    def test_staged_header(self):
        build_lean_modules("SoraSwap.PublisherToken")
        program = """
import SoraSwap.PublisherToken
open SoraSwap.PublisherToken.Projection
#eval (List.range 256).map fun n =>
  let wire : List UInt8 := [33, UInt8.ofNat n, 126]
  header false (some (wire ++ [10])) == some wire
#eval [header false none, header true (some [33]), header false (some []),
       header false (some [10]), header false (some [33,10,10]),
       header false (some [33,13,10]), header false (some [33,10]),
       header false (some [33])].map Option.isSome
"""
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", text=True, input=program, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        data = result.stdout.strip()
        first, end = json.JSONDecoder().raw_decode(data)
        self.assertEqual(first, [33 <= b <= 126 for b in range(256)])
        self.assertEqual(json.loads(data[end:]), [False] * 6 + [True, True])
