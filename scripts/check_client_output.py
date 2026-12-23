#!/usr/bin/env python3
"""Review gate for selected CLI sinks and owned-file failure paths.

Only Python syntax is read. No CLI invocation, client config or credential is
needed. check_privacy.py separately verifies the metadata projection. This
does not discover indirect calls or prove a Python-to-Lean translation.
"""

import ast
from pathlib import Path
from textwrap import dedent


def require(test, where):
    if not test:
        raise ValueError(f"review {where} against SoraSwap.ClientOutput")


class StripErrors(ast.NodeTransformer):
    def visit_Raise(self, node):
        return ast.Raise(exc=None, cause=None)


def block(nodes, expected, label):
    require(list(map(ast.dump, nodes)) == list(map(ast.dump, ast.parse(dedent(expected)).body)), label)


def writer_bindings(module):
    """Protect direct bindings used for publication, rechecks and cleanup."""
    helpers = {"create_owned_file", "_owned_path_for", "_check_owned_output",
               "_discard_unreported_file", "_report_owned_file",
               "unlink_owned_file", "identity"}
    imports = {"os", "tempfile", "stat", "re"}
    protected = helpers | imports | {"ConfigError", "OSError", "FileNotFoundError",
                                    "memoryview", "len", "range", "ValueError", "OWNED_SUFFIX_RE"}
    seen = []
    suffix = [n for n in module.body if isinstance(n, ast.Assign) and
              any(isinstance(t, ast.Name) and t.id == "OWNED_SUFFIX_RE" for t in n.targets)]
    block(suffix, r'OWNED_SUFFIX_RE = re.compile(r"\.d([0-9]+)\.i([0-9]+)\Z")', "cleanup identity suffix")
    errors = [n for n in module.body if isinstance(n, ast.ClassDef) and n.name == "ConfigError"]
    block(errors, '''
        class ConfigError(RuntimeError):
            """A client configuration failed a security or schema invariant."""
    ''', "client error diagnostics")
    for node in ast.walk(module):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.name in protected:
            require(node is errors[0] or (isinstance(node, ast.FunctionDef) and node in module.body
                    and node.name in helpers and not node.decorator_list), "shadowed writer helper")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                name = alias.asname or alias.name.split(".")[0]
                if name in protected or name == "*":
                    require(node in module.body and isinstance(node, ast.Import) and name in imports
                            and alias.name == name and not alias.asname, "writer dependency import")
                    seen.append(name)
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load) and node.id in protected:
            require(node is suffix[0].targets[0], "reassigned writer or cleanup binding")
        if isinstance(node, ast.arg):
            require(node.arg not in protected, "shadowed writer parameter")
        if isinstance(node, ast.Attribute) and not isinstance(node.ctx, ast.Load):
            root = node.value
            while isinstance(root, ast.Attribute):
                root = root.value
            require(not isinstance(root, ast.Name) or root.id not in protected, "writer dependency assignment")
        if isinstance(node, (ast.ExceptHandler, ast.MatchAs, ast.MatchStar)):
            require(node.name not in protected, "writer binding")
        if isinstance(node, ast.MatchMapping):
            require(node.rest not in protected, "writer binding")
    require(sorted(seen) == sorted(imports), "writer dependencies")


def check(source):
    # Preserve raise arguments and causes here. The separate identity projection
    # uses StripErrors only for its successful read paths.
    module = ast.parse(source)
    writer_bindings(module)

    def function(name):
        matches = [x for x in module.body if isinstance(x, ast.FunctionDef) and x.name == name]
        require(len(matches) == 1 and not matches[0].decorator_list, name)
        return matches[0]

    parser = function("build_parser")
    commands = [ast.literal_eval(n.args[0]) for n in ast.walk(parser)
                if isinstance(n, ast.Call) and ast.unparse(n.func) == "subparsers.add_parser"]
    require(commands == ["inspect", "materialize", "local-treasury", "private-key-file",
                         "write-secret", "assert-output-clean", "release-curl-output", "unlink-owned",
                         "create-owned-dir", "cleanup-owned-dir"], "CLI commands")
    formats = [n for n in parser.body if isinstance(n, ast.Expr)
               and isinstance(n.value, ast.Call) and n.value.args
               and ast.unparse(n.value.args[0]) == "'--format'"]
    block(formats, """
        inspect.add_argument("--format", choices=("metadata", "curl", "auth-toml"), default="metadata")
    """, "inspect formats")

    block(function("curl_auth_directive").body, """
        auth = data.get("basic_auth")
        if auth is None:
            return ""
        joined = f"{auth['web_login']}:{auth['password']}"
        encoded = base64.b64encode(joined.encode("utf-8")).decode("ascii")
        return f'header = "Authorization: Basic {encoded}"'
    """, "curl authentication directive")

    # Pin the command and format branches, their outputs and their returns.
    main = function("main")
    block(main.body, r"""
        args = build_parser().parse_args()
        if args.command == "unlink-owned":
            unlink_owned_file(args.path)
            return 0
        if args.command == "create-owned-dir":
            print(create_owned_directory(family=args.family))
            return 0
        if args.command == "cleanup-owned-dir":
            cleanup_owned_directory(args.path)
            return 0
        if args.command == "write-secret":
            raw = sys.stdin.buffer.read(MAX_SECRET_BYTES + 1)
            if len(raw) > MAX_SECRET_BYTES:
                raise ConfigError("secret payload is too large")
            _report_owned_file(create_owned_file(raw, family=args.family))
            return 0
        config_options = dict(production=args.production, repo_root=args.repo_root,
            taira_chain_id=args.taira_chain_id, taira_network_id=args.taira_network_id,
            taira_discriminant=args.taira_discriminant)
        data, config_stat, metadata = load_config(args.config, **config_options)
        if args.command == "release-curl-output":
            return release_curl_output(args, data, config_stat)
        if args.public_env == "testnet" and args.command in {"inspect", "private-key-file"}:
            _validate_taira_identity(data["account"], metadata, args.taira_chain_id,
                                     args.taira_network_id, args.taira_discriminant)
        if args.command == "local-treasury":
            local_treasury(Path(args.config), data, metadata, args.public_env, config_options,
                           create=args.create)
            return 0
        if args.command == "assert-output-clean":
            raw = sys.stdin.buffer.read(MAX_DIAGNOSTIC_BYTES + 1)
            if len(raw) > MAX_DIAGNOSTIC_BYTES:
                raise ConfigError(f"command output exceeds {MAX_DIAGNOSTIC_BYTES} bytes")
            assert_output_has_no_credentials(raw, data, secret_files=args.secret_file, protect_prefixes=True)
            return 0
        if args.command == "inspect":
            if args.format == "metadata":
                rendered_metadata = json.dumps(metadata, separators=(",", ":"), ensure_ascii=False)
                if not public_key_role_ok(rendered_metadata, data["account"].get("private_key")):
                    raise ConfigError("invalid public client metadata")
                print(rendered_metadata)
            elif args.format == "auth-toml":
                auth = data.get("basic_auth")
                if auth is not None:
                    print("[basic_auth]")
                    print(f"web_login = {_toml_string(auth['web_login'])}")
                    print(f"password = {_toml_string(auth['password'])}")
            else:
                if not public_key_role_ok(metadata["torii_origin"], data["account"].get("private_key")):
                    raise ConfigError("invalid public client origin")
                print(metadata["torii_origin"])
                print(curl_auth_directive(data) or "-")
            return 0
        if args.command == "private-key-file":
            account = data.get("account")
            if not isinstance(account, dict):
                raise ConfigError("client config account must be a table")
            private_key = account.get("private_key")
            private_key = _nonempty_string(private_key, "client config account.private_key")
            _report_owned_file(create_owned_file((private_key + "\n").encode("utf-8"), family=args.family))
            return 0
        if args.command == "materialize":
            public_key_override, private_key_override = parse_secret_overrides()
            rendered = _render_config(data, metadata, public_env=args.public_env,
                taira_chain_id=args.taira_chain_id, taira_network_id=args.taira_network_id,
                taira_discriminant=args.taira_discriminant, public_key_override=public_key_override,
                private_key_override=private_key_override)
            _report_owned_file(create_owned_file(rendered, family=args.family))
            return 0
        raise AssertionError(args.command)
    """, "CLI dispatch and stdout")
    treasury = function("local_treasury")
    block(treasury.body[-6:], """
        if not create:
            signer, opened, selected = load_config(str(treasury), **config_options)
            if stat.S_IMODE(opened.st_mode) != 0o600 or opened.st_nlink != 1 or opened.st_uid != os.geteuid():
                raise ConfigError("local treasury client must have mode 0600, one hard link and be owned by the user")
            fields = ("chain", "network_id", "torii_url", "chain_discriminant")
            if any(selected[key] != metadata[key] for key in fields):
                raise ConfigError("local treasury must match the generated network and client")
            _nonempty_string(signer["account"].get("private_key"), "local treasury private key")
            if not public_key_role_ok(selected["account_public_key"], data["account"].get("private_key")):
                raise ConfigError("invalid local treasury public key")
            print(_nonempty_string(selected["account_public_key"], "local treasury public key"))
            return
        public_key, private_key = parse_secret_overrides()
        if not public_key or not private_key or public_key == metadata["account_public_key"]:
            raise ConfigError("local treasury requires a separate keypair")
        rendered = _render_config(data, metadata, public_env="",
            taira_chain_id=config_options["taira_chain_id"], taira_network_id=config_options["taira_network_id"],
            taira_discriminant=config_options["taira_discriminant"], public_key_override=public_key,
            private_key_override=private_key)
        staged = create_owned_file(rendered, family="treasury", directory=str(treasury.parent))
        try:
            _rename_noreplace(staged, str(treasury))
        except ConfigError:
            unlink_owned_file(staged)
            raise
    """, "treasury output")
    block(function("_toml_string").body, "return json.dumps(value, ensure_ascii=False)", "auth quoting")
    block(function("parse_secret_overrides").body[-5:], """
        public_key = value.get("public_key")
        private_key = value.get("private_key")
        if public_key is not None:
            public_key = _nonempty_string(public_key, "public key override")
        if private_key is not None:
            private_key = _nonempty_string(private_key, "private key override")
        return public_key, private_key
    """, "override fields")
    renderer = function("_render_config")
    block([n for n in renderer.body if isinstance(n, ast.Assign) and
           ast.unparse(n.targets[0]) in {"auth", "account", "private_key"}], """
        account = data.get("account")
        auth = data.get("basic_auth")
        private_key = private_key_override or account.get("private_key")
        private_key = _nonempty_string(private_key, "client config account.private_key")
    """, "key selection")
    block(renderer.body[-3:], r"""
        lines += ["", "[account]", f"public_key = {_toml_string(public_key)}",
                  f"private_key = {_toml_string(private_key)}", f"chain_discriminant = {discriminant}",
                  "", "[transaction]", f"time_to_live_ms = {ttl_ms}", f"status_timeout_ms = {status_timeout_ms}",
                  "nonce = " + ("true" if nonce else "false")]
        if auth is not None:
            lines += ["", "[basic_auth]", f"web_login = {_toml_string(auth['web_login'])}",
                      f"password = {_toml_string(auth['password'])}"]
        return ("\n".join(lines) + "\n").encode("utf-8")
    """, "rendered credentials")

    block([function("_owned_path_for")], """
        def _owned_path_for(path: str, metadata: os.stat_result) -> str:
            return f"{path}.d{metadata.st_dev}.i{metadata.st_ino}"
    """, "path identity suffix")
    writer = function("create_owned_file")
    block([writer], """
        def create_owned_file(content: bytes, *, family: str, directory: str | None = None) -> str:
            safe_family = re.sub(r"[^A-Za-z0-9_.-]", "-", family) or "secret"
            target_dir = os.path.realpath(os.path.abspath(directory or os.environ.get("TMPDIR") or tempfile.gettempdir()))
            fd = -1
            initial_path = ""
            owned_path = ""
            try:
                fd, initial_path = tempfile.mkstemp(prefix=f"soraswap-{safe_family}.", dir=target_dir)
                os.fchmod(fd, 0o600)
                opened = os.fstat(fd)
                if not stat.S_ISREG(opened.st_mode) or opened.st_nlink != 1:
                    raise ConfigError("generated secret file is not a single-link regular file")
                owned_path = _owned_path_for(initial_path, opened)
                os.link(initial_path, owned_path, follow_symlinks=False)
                os.unlink(initial_path)
                initial_path = ""
                view = memoryview(content)
                while view:
                    _check_owned_output(fd, opened, owned_path, len(content) - len(view))
                    written = os.write(fd, view)
                    if written <= 0:
                        raise ConfigError("could not write generated secret file")
                    view = view[written:]
                os.fsync(fd)
                _check_owned_output(fd, opened, owned_path, len(content))
                writer, fd = fd, -1
                os.close(writer)
                return owned_path
            except (OSError, ConfigError):
                if initial_path and fd >= 0:
                    try:
                        current = os.lstat(initial_path)
                        opened_now = os.fstat(fd)
                        if (current.st_dev, current.st_ino) == (opened_now.st_dev, opened_now.st_ino):
                            os.unlink(initial_path)
                    except OSError:
                        pass
                if owned_path:
                    _discard_unreported_file(owned_path)
                raise
            finally:
                if fd >= 0:
                    os.close(fd)
    """, "private file publication, failure cleanup and descriptor close")
    block([function("_discard_unreported_file")], """
        def _discard_unreported_file(owned_path: str) -> None:
            for _ in range(2):
                try:
                    unlink_owned_file(owned_path)
                    return
                except (OSError, ConfigError):
                    continue
    """, "bounded cleanup of unreported files")
    reporter = function("_report_owned_file")
    block([reporter], r"""
        def _report_owned_file(owned_path: str) -> None:
            complete = False
            try:
                line = os.fsencode(owned_path) + b"\n"
                complete = os.write(1, line) == len(line)
            except (OSError, ValueError):
                pass
            finally:
                if not complete:
                    _discard_unreported_file(owned_path)
            if not complete:
                raise ConfigError("could not report generated secret file")
    """, "unbuffered owned path handoff")
    block([function("_check_owned_output")], '''
        def _check_owned_output(fd: int, opened: os.stat_result, owned_path: str, expected_size: int) -> None:
            """Check the descriptor and published name at a secret output boundary."""
            final = os.fstat(fd)
            if (final.st_dev != opened.st_dev or final.st_ino != opened.st_ino
                    or not stat.S_ISREG(final.st_mode) or stat.S_IMODE(final.st_mode) != 0o600
                    or final.st_nlink != 1 or final.st_size != expected_size or final.st_uid != os.geteuid()):
                raise ConfigError("generated secret file identity changed")
            path_stat = os.lstat(owned_path)
            if identity(final) != identity(path_stat):
                raise ConfigError("generated secret path no longer names its opened file")
    ''', "secret file identity, size and permissions")
    # check_client_cleanup independently projects the metadata comparison
    # and the implementation of unlink_owned_file into ClientCleanup.
    function("identity")
    function("unlink_owned_file")
    for helper in [writer, function("create_owned_directory")]:
        block([n for n in ast.walk(helper) if isinstance(n, ast.Return)], "return owned_path", helper.name)
    # The callers of the response writer are checked by check_client_echo.
    curl_writer = function("write_curl_bytes")
    block(curl_writer.body, """
        view = memoryview(raw)
        while view:
            written = os.write(fd, view)
            if written <= 0:
                raise ConfigError("incomplete curl output write")
            view = view[written:]
    """, "curl response byte writer")
    handler = [n for n in module.body if isinstance(n, ast.If) and ast.unparse(n.test) == "__name__ == '__main__'"]
    block(handler, """
        if __name__ == "__main__":
            try:
                raise SystemExit(main())
            except ConfigError as exc:
                print(str(exc), file=sys.stderr)
                raise SystemExit(1)
    """, "CLI failure diagnostics")
    # Cover direct prints outside the checked dispatch and byte sinks.
    outputs = [n for n in ast.walk(module) if isinstance(n, ast.Call)
               and ast.unparse(n.func) in {"print", "os.write"}]
    known = {node for span in [main, curl_writer, *treasury.body[-6:], writer, reporter, *handler]
             for node in ast.walk(span)}
    require(all(n in known for n in outputs), "additional output")
    require(not any(isinstance(n, ast.Attribute) and ast.unparse(n) == "sys.stdout"
                    for n in ast.walk(module)), "direct stdout access")


if __name__ == "__main__":
    check(Path(__file__).with_name("secure_client_config.py").read_text(encoding="utf-8"))
    print("Checked secure client output dispatch, credential selection and private file sinks")
