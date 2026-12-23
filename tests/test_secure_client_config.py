import errno
import importlib.util
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from unittest import mock


REPO_ROOT = Path(__file__).resolve().parent.parent
MODULE_PATH = REPO_ROOT / "scripts" / "secure_client_config.py"
TAIRA_NETWORK_ID = "hash:82531CE8EAE8BFF6BEECA4698BFD13A3BC8BEC5F0EE0D23D428C97FC17AB0F3B#3E94"
PRODUCTION_NETWORK_ID = "hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0"
spec = importlib.util.spec_from_file_location("soraswap_secure_client_config", MODULE_PATH)
secure_config = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(secure_config)


class SecureClientConfigTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name).resolve()
        self.config = self.root / "config" / "production" / "production.client.toml"
        self.config.parent.mkdir(parents=True)
        self.config.write_text(
            """chain = "production-chain"
network_id = "hash:32C903E5B3497E34C2B844EBFE8A39C19E6CF8F95D44C1FFB8BA9DCB42F91149#A2F0"
torii_url = "https://production.sora.org/"

[account]
public_key = "ed0120aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private_key = "802620bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
chain_discriminant = 991

[basic_auth]
web_login = "operator"
password = "fixture-password"
""",
            encoding="utf-8",
        )
        self.config.chmod(0o600)

    def tearDown(self) -> None:
        self.temporary.cleanup()

    def load(self):
        return secure_config.load_config(
            str(self.config),
            production=True,
            repo_root=str(self.root),
            taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
            taira_network_id=TAIRA_NETWORK_ID,
            taira_discriminant=369,
        )

    def test_secure_load_returns_coherent_metadata(self) -> None:
        data, opened, metadata = self.load()
        self.assertEqual(data["chain"], "production-chain")
        self.assertEqual(metadata["torii_origin"], "https://production.sora.org")
        self.assertEqual(metadata["network_id"], PRODUCTION_NETWORK_ID)
        self.assertTrue(metadata["basic_auth_configured"])
        self.assertEqual(stat.S_IMODE(opened.st_mode), 0o600)

    def test_cli_keeps_the_file_only_when_the_full_path_is_delivered(self) -> None:
        stage = self.root / "private staging"
        stage.mkdir()
        base = [sys.executable, "-I", "-B", str(MODULE_PATH), "--repo-root", str(self.root),
                "--taira-chain-id", "taira", "--taira-network-id", TAIRA_NETWORK_ID,
                "--taira-discriminant", "369"]
        for command in ("write-secret", "private-key-file", "materialize"):
            with self.subTest(command=command):
                args = base + [command]
                if command != "write-secret":
                    args.extend(["--config", str(self.config), "--production"])
                data = b"fixture token\n" if command == "write-secret" else b""
                result = subprocess.run(args, env={"TMPDIR": str(stage)}, input=data,
                                        capture_output=True, check=True)
                created, = stage.iterdir()
                self.assertEqual(result.stdout, os.fsencode(created) + b"\n")
                self.assertEqual(result.stderr, b"")
                secure_config.unlink_owned_file(str(created))

                # No reader exists at the instant the producer reports the path.
                reader, writer = os.pipe()
                os.close(reader)
                try:
                    failed = subprocess.run(args, env={"TMPDIR": str(stage)}, input=data,
                                            stdout=writer, stderr=subprocess.PIPE)
                finally:
                    os.close(writer)
                self.assertEqual(failed.returncode, 1)
                self.assertEqual(failed.stderr, b"could not report generated secret file\n")
                self.assertEqual(list(stage.iterdir()), [])

    def test_secure_load_rejects_ancestor_symlink(self) -> None:
        alias = self.root / "config-alias"
        alias.symlink_to(self.root / "config", target_is_directory=True)
        with self.assertRaisesRegex(secure_config.ConfigError, "opened securely"):
            secure_config.load_config(
                str(alias / "production" / self.config.name),
                production=True,
                repo_root=str(self.root),
                taira_chain_id="taira",
                taira_network_id=TAIRA_NETWORK_ID,
                taira_discriminant=369,
            )

    def test_generated_network_identity_file_is_pinned_in_materialized_config(self):
        path = self.config.parent / "genesis.expected_hash"
        path.write_text(PRODUCTION_NETWORK_ID + "\n")
        self.config.write_text(self.config.read_text().replace(
            f'network_id = "{PRODUCTION_NETWORK_ID}"',
            'network_id_file = "genesis.expected_hash"\nhttp_transport_policy = "ordinary"',
        ))
        data, _, metadata = self.load()
        self.assertEqual(metadata["network_id"], PRODUCTION_NETWORK_ID)
        rendered = secure_config._render_config(
            data, metadata, public_env="production", public_key_override=None, private_key_override=None,
            taira_chain_id="taira", taira_network_id=TAIRA_NETWORK_ID, taira_discriminant=369,
        )
        materialized = tomllib.loads(rendered.decode("utf-8"))
        self.assertEqual(materialized["network_id"], PRODUCTION_NETWORK_ID)
        self.assertNotIn("network_id_file", materialized)
        self.assertEqual(materialized["http_transport_policy"], "ordinary")
        for contents in (PRODUCTION_NETWORK_ID, PRODUCTION_NETWORK_ID + "\r\n",
                         PRODUCTION_NETWORK_ID + "\n\n", PRODUCTION_NETWORK_ID[:-4] + "0000\n"):
            path.write_bytes(contents.encode())
            with self.assertRaises(secure_config.ConfigError):
                self.load()
        with self.assertRaisesRegex(secure_config.ConfigError, "mutually exclusive"):
            secure_config.resolve_network_id(
                {"network_id": PRODUCTION_NETWORK_ID, "network_id_file": path.name}, self.config,
            )

    def test_secure_load_rejects_replacement_between_stat_and_open(self) -> None:
        original_path = self.config.with_name("opened-original.toml")
        real_open = secure_config.os.open
        raced = False

        def replacing_open(path, flags, *args, **kwargs):
            nonlocal raced
            if path == self.config.name and not (flags & getattr(os, "O_DIRECTORY", 0)) and not raced:
                raced = True
                os.replace(self.config, original_path)
                shutil.copyfile(original_path, self.config)
                self.config.chmod(0o600)
            return real_open(path, flags, *args, **kwargs)

        with mock.patch.object(secure_config.os, "open", side_effect=replacing_open):
            with self.assertRaisesRegex(secure_config.ConfigError, "changed while it was being opened"):
                self.load()
        self.assertTrue(raced)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "FIFO support is required")
    def test_secure_load_rejects_fifo_without_blocking(self) -> None:
        fifo = self.config.with_name("production.client.fifo")
        os.mkfifo(fifo, 0o600)
        self.config.unlink()
        fifo.rename(self.config)

        with self.assertRaisesRegex(secure_config.ConfigError, "non-symlink regular file"):
            self.load()

    def test_secure_load_rejects_in_place_change_while_reading(self) -> None:
        real_read = secure_config.os.read
        raced = False

        def changing_read(descriptor, size):
            nonlocal raced
            chunk = real_read(descriptor, size)
            if chunk and not raced:
                raced = True
                with self.config.open("r+b", buffering=0) as handle:
                    handle.seek(0)
                    handle.write(b"Chain")
                    os.fsync(handle.fileno())
            return chunk

        with mock.patch.object(secure_config.os, "read", side_effect=changing_read):
            with self.assertRaisesRegex(secure_config.ConfigError, "changed while it was being read"):
                self.load()
        self.assertTrue(raced)

    def test_secure_load_rejects_mode_and_hardlink_violations(self) -> None:
        self.config.chmod(0o640)
        with self.assertRaisesRegex(secure_config.ConfigError, "mode 0600"):
            self.load()
        self.config.chmod(0o600)
        linked = self.config.with_name("linked.toml")
        os.link(self.config, linked)
        with self.assertRaisesRegex(secure_config.ConfigError, "exactly one hard link"):
            self.load()

    def test_owned_file_cleanup_refuses_replacement(self) -> None:
        path = Path(secure_config.create_owned_file(b"secret\n", family="replacement-test"))
        self.assertTrue(path.is_absolute())
        self.assertEqual(path, path.resolve())
        original = path.with_name("original-secret")
        path.rename(original)
        path.write_bytes(b"replacement")
        path.chmod(0o600)
        with self.assertRaisesRegex(secure_config.ConfigError, "replaced"):
            secure_config.unlink_owned_file(str(path))
        self.assertEqual(path.read_bytes(), b"replacement")
        path.unlink()
        original.unlink()

    def test_owned_file_cleanup_refuses_multiply_linked_file(self) -> None:
        path = Path(secure_config.create_owned_file(b"secret\n", family="hardlink-test"))
        linked = path.with_name("linked-copy")
        os.link(path, linked)
        with self.assertRaisesRegex(secure_config.ConfigError, "multiply-linked"):
            secure_config.unlink_owned_file(str(path))
        linked.unlink()
        secure_config.unlink_owned_file(str(path))
        self.assertFalse(path.exists())

    @unittest.skipUnless(hasattr(os, "mkfifo"), "FIFO support is required")
    def test_owned_file_cleanup_rejects_fifo_replacement_without_blocking(self) -> None:
        path = Path(secure_config.create_owned_file(b"secret\n", family="fifo-cleanup"))
        original = path.with_name("fifo-cleanup-original")
        path.rename(original)
        os.mkfifo(path, 0o600)
        try:
            with self.assertRaisesRegex(secure_config.ConfigError, "replaced"):
                secure_config.unlink_owned_file(str(path))
            self.assertTrue(stat.S_ISFIFO(path.lstat().st_mode))
        finally:
            path.unlink()
            original.unlink()

    def test_owned_file_creation_does_not_delete_raced_replacement(self) -> None:
        real_lstat = secure_config.os.lstat
        published_path: Path | None = None
        displaced_path: Path | None = None
        raced = False

        def replacing_lstat(path, *args, **kwargs):
            nonlocal published_path, displaced_path, raced
            candidate = Path(path)
            if secure_config.OWNED_SUFFIX_RE.search(str(candidate)) and not raced:
                raced = True
                published_path = candidate
                displaced_path = candidate.with_name("displaced-original")
                candidate.rename(displaced_path)
                candidate.write_bytes(b"replacement")
                candidate.chmod(0o600)
            return real_lstat(path, *args, **kwargs)

        with mock.patch.object(secure_config.os, "lstat", side_effect=replacing_lstat):
            with self.assertRaisesRegex(secure_config.ConfigError, "no longer names"):
                secure_config.create_owned_file(b"secret\n", family="publication-race")

        self.assertTrue(raced)
        assert published_path is not None and displaced_path is not None
        self.assertEqual(published_path.read_bytes(), b"replacement")
        published_path.unlink()
        displaced_path.unlink()

    def test_render_rejects_cross_origin_authenticated_override(self) -> None:
        data, _, metadata = self.load()
        with mock.patch.dict(os.environ, {"SORASWAP_TORII_URL": "https://evil.invalid/"}):
            with self.assertRaisesRegex(secure_config.ConfigError, "configured origin"):
                secure_config._render_config(
                    data,
                    metadata,
                    public_env="production",
                    taira_chain_id="taira",
                    taira_network_id=TAIRA_NETWORK_ID,
                    taira_discriminant=369,
                    public_key_override=None,
                    private_key_override=None,
                )

    def test_render_preserves_network_id_and_domainless_alias_scope(self) -> None:
        data, _, metadata = self.load()
        rendered = secure_config._render_config(
            data,
            metadata,
            public_env="production",
            taira_chain_id="taira",
            taira_network_id=TAIRA_NETWORK_ID,
            taira_discriminant=369,
            public_key_override=None,
            private_key_override=None,
        )
        materialized = tomllib.loads(rendered.decode("utf-8"))
        self.assertEqual(materialized["network_id"], PRODUCTION_NETWORK_ID)
        self.assertNotIn("domain", materialized["account"])

    def test_local_config_preserves_selected_network_prefix(self):
        data, _, metadata = self.load()
        with mock.patch.dict(os.environ, {}, clear=True):
            rendered = secure_config._render_config(
                data, metadata, public_env="local", taira_chain_id="taira",
                taira_network_id=TAIRA_NETWORK_ID, taira_discriminant=369,
                public_key_override=None, private_key_override=None,
            )
        self.assertEqual(tomllib.loads(rendered.decode())["account"]["chain_discriminant"], 991)

    def test_render_requires_exact_current_taira_identity(self) -> None:
        data = {
            "account": {
                "profile": "taira",
                "public_key": "ed0120" + "a" * 64,
                "private_key": "802620" + "b" * 64,
            }
        }
        metadata = {
            "chain": "fc56984b-2be7-431d-840e-21514d1883f0",
            "network_id": TAIRA_NETWORK_ID,
            "torii_url": "https://taira.sora.org/",
            "torii_origin": "https://taira.sora.org",
            "chain_discriminant": None,
        }
        rendered = secure_config._render_config(
            data,
            metadata,
            public_env="testnet",
            taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
            taira_network_id=TAIRA_NETWORK_ID,
            taira_discriminant=369,
            public_key_override=None,
            private_key_override=None,
        )
        materialized = tomllib.loads(rendered.decode("utf-8"))
        self.assertEqual(materialized["chain"], metadata["chain"])
        self.assertEqual(materialized["account"]["chain_discriminant"], 369)

        with mock.patch.dict(
            os.environ,
            {
                "SORASWAP_TESTNET_CHAIN_ID": "retired-chain-override",
                "SORASWAP_TESTNET_CHAIN_DISCRIMINANT": "991",
            },
            clear=False,
        ), self.assertRaisesRegex(secure_config.ConfigError, "unsupported Taira identity override"):
            secure_config._render_config(
                data,
                metadata,
                public_env="testnet",
                taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
                taira_network_id=TAIRA_NETWORK_ID,
                taira_discriminant=369,
                public_key_override=None,
                private_key_override=None,
            )

        for retired_name in (
            "SORASWAP_TESTNET_CHAIN_ID",
            "SORASWAP_TESTNET_CHAIN_DISCRIMINANT",
        ):
            with self.subTest(retired_name=retired_name), mock.patch.dict(
                os.environ,
                {retired_name: ""},
                clear=False,
            ), self.assertRaisesRegex(
                secure_config.ConfigError, "unsupported Taira identity override"
            ):
                secure_config._render_config(
                    data,
                    metadata,
                    public_env="testnet",
                    taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
                    taira_network_id=TAIRA_NETWORK_ID,
                    taira_discriminant=369,
                    public_key_override=None,
                    private_key_override=None,
                )

        for field, value, message in (
            ("chain", "wrong-chain", "canonical Taira chain"),
            ("network_id", PRODUCTION_NETWORK_ID, "canonical Taira network"),
            ("chain_discriminant", 991, "canonical Taira"),
        ):
            invalid = dict(metadata)
            invalid[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(secure_config.ConfigError, message):
                secure_config._render_config(
                    data,
                    invalid,
                    public_env="testnet",
                    taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
                    taira_network_id=TAIRA_NETWORK_ID,
                    taira_discriminant=369,
                    public_key_override=None,
                    private_key_override=None,
                )

    def test_secure_load_requires_canonical_network_id(self) -> None:
        original = self.config.read_text(encoding="utf-8")
        self.config.write_text(original.replace(f'network_id = "{PRODUCTION_NETWORK_ID}"\n', ""), encoding="utf-8")
        with self.assertRaisesRegex(secure_config.ConfigError, "client config requires network_id or network_id_file"):
            self.load()

        self.config.write_text(
            original.replace(PRODUCTION_NETWORK_ID, PRODUCTION_NETWORK_ID.lower()),
            encoding="utf-8",
        )
        with self.assertRaisesRegex(secure_config.ConfigError, "must be canonical"):
            self.load()

    def test_nonproduction_load_rejects_flat_account_credentials(self) -> None:
        flat_config = self.root / "flat.client.toml"
        flat_config.write_text(
            f'''chain = "local-chain"
network_id = "{PRODUCTION_NETWORK_ID}"
torii_url = "http://127.0.0.1:8080/"
public_key = "ed0120aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private_key = "802620bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
''',
            encoding="utf-8",
        )
        with self.assertRaisesRegex(secure_config.ConfigError, "account must be a table"):
            secure_config.load_config(
                str(flat_config),
                production=False,
                repo_root=str(self.root),
                taira_chain_id="fc56984b-2be7-431d-840e-21514d1883f0",
                taira_network_id=TAIRA_NETWORK_ID,
                taira_discriminant=369,
            )

    def test_production_rejects_taira_network_id(self) -> None:
        original = self.config.read_text(encoding="utf-8")
        self.config.write_text(original.replace(PRODUCTION_NETWORK_ID, TAIRA_NETWORK_ID), encoding="utf-8")
        with self.assertRaisesRegex(secure_config.ConfigError, "canonical Taira network"):
            self.load()

    def test_output_check_rejects_config_and_file_secret_echoes(self) -> None:
        data, _, _ = self.load()
        joined = "operator:fixture-password"
        encoded = secure_config.base64.b64encode(joined.encode("utf-8")).decode("ascii")
        external = Path(secure_config.create_owned_file(b"api-token-value\n", family="api-token"))
        try:
            hostile_outputs = (
                b"fixture-password",
                f"Basic {encoded}".encode("utf-8"),
                data["account"]["private_key"].encode("utf-8"),
                secure_config.base64.b64encode(
                    data["account"]["private_key"].encode("utf-8")
                ),
                b"api-token-value",
            )
            for output in hostile_outputs:
                with self.subTest(output=output[:16]):
                    with self.assertRaisesRegex(secure_config.ConfigError, "credential material"):
                        secure_config.assert_output_has_no_credentials(
                            output,
                            data,
                            secret_files=[str(external)],
                        )
            secure_config.assert_output_has_no_credentials(
                b'{"status":"completed"}',
                data,
                secret_files=[str(external)],
            )
        finally:
            secure_config.unlink_owned_file(str(external))


class OwnedFileWriteTests(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()

    def create(self) -> Path:
        return Path(secure_config.create_owned_file(b"abcde", family="fixture", directory=str(self.root)))

    def assert_closed(self, fd: int) -> None:
        with self.assertRaises(OSError) as caught:
            os.fstat(fd)
        self.assertEqual(caught.exception.errno, errno.EBADF)

    def test_publication_failure_removes_initial_link_before_owned_path(self) -> None:
        real_unlink = os.unlink
        removed = []
        failure = PermissionError("initial unlink refused once")

        def refuse_once(path):
            removed.append((Path(path), os.lstat(path).st_nlink))
            if len(removed) == 1:
                raise failure
            real_unlink(path)

        with mock.patch.object(os, "unlink", side_effect=refuse_once), \
                mock.patch.object(os, "fchmod", wraps=os.fchmod) as chmod, \
                mock.patch.object(os, "write", wraps=os.write) as write:
            with self.assertRaises(PermissionError) as caught:
                self.create()
        self.assertIs(caught.exception, failure)
        self.assert_closed(chmod.call_args.args[0])
        write.assert_not_called()
        (first, links), (retry, again), (published, last) = removed
        self.assertEqual(first, retry)
        self.assertTrue(published.name.startswith(first.name + ".d"))
        self.assertEqual((links, again, last), (2, 2, 1))
        self.assertEqual(list(self.root.iterdir()), [])

    def test_partial_write_and_sync_errors_remove_published_file_and_close(self) -> None:
        real_write = os.write
        for phase in ("write", "fsync"):
            with self.subTest(phase=phase):
                failure = OSError(errno.EIO, "synthetic write failure")

                def short_write(fd, view):
                    if phase == "write" and len(view) < 5:
                        raise failure
                    return real_write(fd, view[:2])

                with mock.patch.object(os, "write", side_effect=short_write) as write, \
                        mock.patch.object(os, "fsync", side_effect=failure) as sync:
                    with self.assertRaises(OSError) as caught:
                        self.create()
                self.assertIs(caught.exception, failure)
                self.assert_closed(write.call_args.args[0])
                self.assertEqual(write.call_count, 2 if phase == "write" else 3)
                self.assertEqual(sync.call_count, int(phase == "fsync"))
                self.assertEqual(list(self.root.iterdir()), [])

    def test_denied_cleanup_keeps_only_private_prefix_and_closes_both_descriptors(self) -> None:
        real_write, real_unlink = os.write, os.unlink

        def stall(fd, view):
            return real_write(fd, view[:2]) if len(view) == 5 else 0

        def deny_published(path):
            if secure_config.OWNED_SUFFIX_RE.search(path):
                raise PermissionError("synthetic cleanup denial")
            real_unlink(path)

        with mock.patch.object(os, "write", side_effect=stall) as write, \
                mock.patch.object(os, "unlink", side_effect=deny_published), \
                mock.patch.object(os, "close", wraps=os.close) as close:
            with self.assertRaisesRegex(secure_config.ConfigError, "^could not write generated secret file$"):
                self.create()
        writer = write.call_args.args[0]
        first, retry, final = [call.args[0] for call in close.call_args_list]
        self.assertNotIn(writer, (first, retry))
        self.assertEqual(final, writer)
        self.assert_closed(writer)
        self.assert_closed(first)
        self.assert_closed(retry)
        path, = self.root.iterdir()
        saved = path.lstat()
        self.assertTrue(stat.S_ISREG(saved.st_mode))
        self.assertEqual((saved.st_uid, stat.S_IMODE(saved.st_mode), saved.st_nlink), (os.geteuid(), 0o600, 1))
        self.assertEqual(path.read_bytes(), b"ab")
        secure_config.unlink_owned_file(str(path))
        self.assertEqual(list(self.root.iterdir()), [])

    def test_sync_failure_retries_guarded_cleanup_and_preserves_error(self) -> None:
        real_unlink = secure_config.unlink_owned_file
        failure = OSError(errno.EIO, "synthetic sync failure")

        def refuse_once(path):
            if unlink.call_count == 1:
                raise PermissionError("synthetic removal failure")
            real_unlink(path)

        with mock.patch.object(os, "fsync", side_effect=failure) as sync, \
                mock.patch.object(secure_config, "unlink_owned_file", side_effect=refuse_once) as unlink:
            with self.assertRaises(OSError) as caught:
                self.create()
        self.assertIs(caught.exception, failure)
        self.assert_closed(sync.call_args.args[0])
        first, retry = unlink.call_args_list
        self.assertEqual(first, retry)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_delayed_close_failure_reclaims_name_without_retrying_writer(self) -> None:
        real_close = os.close
        for released in (False, True):
            with self.subTest(released=released):
                failure = OSError(errno.EIO, "synthetic close failure")

                def fail_writer(fd):
                    if close.call_count == 1:
                        if released:
                            real_close(fd)
                        raise failure
                    real_close(fd)

                with mock.patch.object(os, "close", side_effect=fail_writer) as close:
                    with self.assertRaises(OSError) as caught:
                        self.create()
                writer, cleanup = (call.args[0] for call in close.call_args_list)
                if not released:
                    # Simulate process exit releasing the ambiguous writer handle.
                    try:
                        self.assertNotEqual(writer, cleanup)
                        self.assertEqual(os.fstat(writer).st_nlink, 0)
                    finally:
                        real_close(writer)
                self.assertIs(caught.exception, failure)
                self.assert_closed(writer)
                self.assert_closed(cleanup)
                self.assertEqual(list(self.root.iterdir()), [])

    def test_incomplete_path_report_never_retries_output(self) -> None:
        for failure in ("encode", "empty", "no newline"):
            with self.subTest(failure=failure):
                path = self.create()
                line = os.fsencode(path) + b"\n"
                with mock.patch.object(os, "fsencode", wraps=os.fsencode) as encode, \
                        mock.patch.object(os, "write", return_value=0 if failure == "empty" else len(line)-1) as write:
                    if failure == "encode":
                        encode.side_effect = UnicodeError("synthetic path encoding failure")
                    with self.assertRaisesRegex(secure_config.ConfigError, "^could not report generated secret file$"):
                        secure_config._report_owned_file(str(path))
                if failure == "encode":
                    write.assert_not_called()
                else:
                    write.assert_called_once_with(1, line)
                self.assertEqual(list(self.root.iterdir()), [])

    def test_report_failure_cleanup_rechecks_replaced_name(self) -> None:
        path = self.create()
        original = self.root / "moved"

        def replace(name):
            Path(name).rename(original)
            path.write_bytes(b"replacement")
            path.chmod(0o600)
            raise PermissionError("synthetic removal failure")

        with mock.patch.object(os, "write", side_effect=BrokenPipeError), \
                mock.patch.object(os, "unlink", side_effect=replace) as unlink, \
                mock.patch.object(secure_config, "unlink_owned_file", wraps=secure_config.unlink_owned_file) as discard:
            with self.assertRaisesRegex(secure_config.ConfigError, "^could not report generated secret file$"):
                secure_config._report_owned_file(str(path))
        self.assertEqual(discard.call_args_list, [mock.call(str(path))] * 2)
        unlink.assert_called_once_with(str(path))
        self.assertEqual(path.read_bytes(), b"replacement")
        self.assertEqual(original.read_bytes(), b"abcde")

    def test_published_file_rechecked_before_first_byte(self) -> None:
        real_unlink = os.unlink
        for change in ("mode", "hardlink"):
            with self.subTest(change=change):
                directory = self.root / change
                directory.mkdir()
                observed = None

                def change_after_publication(path, *args, **kwargs):
                    nonlocal observed
                    real_unlink(path, *args, **kwargs)
                    if observed is None and Path(path).parent == directory:
                        published, = directory.iterdir()
                        # Keep an independent reader even if failure cleanup unlinks it.
                        observed = self.enterContext(published.open("rb"))
                        if change == "mode":
                            published.chmod(0o640)
                        else:
                            os.link(published, directory / "extra-link")

                with mock.patch.object(os, "unlink", side_effect=change_after_publication), \
                        mock.patch.object(os, "write", wraps=os.write) as write:
                    with self.assertRaisesRegex(secure_config.ConfigError, "identity changed"):
                        secure_config.create_owned_file(b"abcde", family="fixture", directory=str(directory))
                write.assert_not_called()
                self.assertIsNotNone(observed)
                self.assertEqual(observed.read(), b"")

    def test_mode_change_after_short_write_stops_retry(self) -> None:
        real_write = os.write
        observed = None

        def change_after_write(fd, data):
            nonlocal observed
            count = real_write(fd, data[:2])
            published, = self.root.iterdir()
            observed = self.enterContext(published.open("rb"))
            os.fchmod(fd, 0o640)
            return count

        with mock.patch.object(os, "write", side_effect=change_after_write) as write:
            with self.assertRaisesRegex(secure_config.ConfigError, "identity changed"):
                self.create()
        write.assert_called_once()
        self.assertEqual(observed.read(), b"ab")

    def test_unmodified_short_writes_finish_in_order(self) -> None:
        real_write = os.write
        with mock.patch.object(os, "write", side_effect=lambda fd, data: real_write(fd, data[:2])) as write:
            path = self.create()
        self.assertEqual(write.call_count, 3)
        self.assert_closed(write.call_args.args[0])
        self.assertEqual(path.read_bytes(), b"abcde")
        self.assertEqual(stat.S_IMODE(path.stat().st_mode), 0o600)

    def test_truncation_at_fsync_prevents_returning_path(self) -> None:
        real_fsync = os.fsync

        def truncate_after_sync(fd):
            real_fsync(fd)
            os.ftruncate(fd, 1)

        with mock.patch.object(os, "fsync", side_effect=truncate_after_sync) as sync:
            with self.assertRaisesRegex(secure_config.ConfigError, "identity changed"):
                self.create()
        sync.assert_called_once()


if __name__ == "__main__":
    unittest.main()
