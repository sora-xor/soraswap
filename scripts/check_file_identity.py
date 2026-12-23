#!/usr/bin/env python3
"""Check selected read paths modeled by formal/SoraSwap/FileIdentity.lean.

Only parse the two Python sources. No application code or config is loaded.
The checks cover observation order, descriptor use, metadata, read bounds and
rejection branches. Path selection, Git policy and post-read parsing are outside
the model. This is a source correspondence check, not a Python semantics proof.
"""

import ast
from copy import deepcopy
from pathlib import Path
from textwrap import dedent

HERE = Path(__file__).resolve().parent


class IgnoreDiagnostics(ast.NodeTransformer):
    def visit_Raise(self, node):
        # On the selected successful paths, these branches must stop execution.
        return ast.Raise(exc=None, cause=None)


def body(tree, name):
    matches = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == name]
    if len(matches) != 1 or matches[0].decorator_list:
        raise ValueError(f"expected one undecorated {name}")
    return IgnoreDiagnostics().visit(deepcopy(matches[0])).body


def match_body(actual, expected, label, *, prefix=False):
    wanted = ast.parse(dedent(expected)).body
    if prefix:
        actual = actual[:len(wanted)]
    if list(map(ast.dump, actual)) != list(map(ast.dump, wanted)):
        raise ValueError(f"review {label} against SoraSwap.FileIdentity")


def check_open(statements, *, signer):
    """Compare the directory walk and both stat/open branches in order."""
    path = "resolved_path" if signer else "path"
    error = "ValueError" if signer else "ConfigError"
    condition = "production" if signer else "repo_root is not None"
    opening = next((s for s in statements if isinstance(s, ast.Try)), None)
    if not opening or len(opening.body) != 1 or not isinstance(opening.body[0], ast.If):
        raise ValueError(f"unrecognized opening for {path}")
    branch = opening.body[0]
    # Omit only the prefix choosing the repository and relative components.
    # Reject an earlier return or replacement of a modeled input in this prefix.
    prelude = branch.body[:-2]
    for stmt in prelude:
        for node in ast.walk(stmt):
            if isinstance(node, (ast.Return, ast.Yield, ast.YieldFrom)) or (
                isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del))
                and node.id in {"production", "read_flags", "dir_flags", "nofollow", "cloexec"}
            ):
                raise ValueError(f"unexpected control flow or flag change in {path} selection")
    branch.body = branch.body[-2:]
    match_body([opening], f"""
        try:
            if {condition}:
                directory_fd = os.open(root, dir_flags)
                try:
                    for component in components[:-1]:
                        next_fd = os.open(component, dir_flags, dir_fd=directory_fd)
                        os.close(directory_fd)
                        directory_fd = next_fd
                    before = os.stat(components[-1], dir_fd=directory_fd, follow_symlinks=False)
                    fd = os.open(components[-1], read_flags, dir_fd=directory_fd)
                finally:
                    os.close(directory_fd)
            else:
                before = os.lstat({path})
                fd = os.open({path}, read_flags)
        except {error}:
            raise
        except OSError as exc:
            raise
    """, f"{path} descriptor opening")
    start = statements.index(opening)
    nonblock = "" if signer else " | getattr(os, 'O_NONBLOCK', 0)"
    flags = dedent(f"""
        nofollow = getattr(os, 'O_NOFOLLOW', 0)
        cloexec = getattr(os, 'O_CLOEXEC', 0)
        read_flags = os.O_RDONLY | cloexec | nofollow{nonblock}
        dir_flags = os.O_RDONLY | cloexec | nofollow | getattr(os, 'O_DIRECTORY', 0)
    """)
    if signer:
        flags = "production = environment == 'production'\n" + flags + dedent("""
            resolved_path = path.expanduser()
            if not resolved_path.is_absolute():
                resolved_path = Path.cwd() / resolved_path
        """)
    match_body(statements[:start], flags, f"{path} opening flags")
    match_body(statements[start + 1:start + 2], """
        if stat.S_ISLNK(before.st_mode) or not stat.S_ISREG(before.st_mode):
            os.close(fd)
            raise
    """, f"{path} regular file guard")
    return statements[start + 2:]


PRIVATE = "(stat.S_IMODE(opened.st_mode) != 0o600 or opened.st_nlink != 1 or opened.st_uid != os.geteuid())"


def check(client, console):
    for tree, name in [(client, "identity"), (console, "_file_identity")]:
        match_body(body(tree, name), """
            return (metadata.st_dev, metadata.st_ino, metadata.st_uid, metadata.st_gid,
                    stat.S_IFMT(metadata.st_mode), stat.S_IMODE(metadata.st_mode),
                    metadata.st_nlink, metadata.st_size, metadata.st_mtime_ns, metadata.st_ctime_ns)
        """, name)
    match_body(check_open(body(client, "_open_regular_nofollow"), signer=False), """
        opened = os.fstat(fd)
        if not stat.S_ISREG(opened.st_mode) or identity(before) != identity(opened):
            os.close(fd)
            raise
        return fd, opened
    """, "CLI descriptor identity")
    match_body([s for s in client.body if isinstance(s, ast.Assign) and any(
        isinstance(t, ast.Name) and t.id == "MAX_CONFIG_BYTES" for t in s.targets
    )], "MAX_CONFIG_BYTES = 1048576", "config byte limit")
    match_body(body(client, "_read_complete"), """
        chunks: list[bytes] = []
        remaining = maximum + 1
        while remaining > 0:
            chunk = os.read(fd, min(65536, remaining))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        content = b"".join(chunks)
        if len(content) > maximum:
            raise
        return content
    """, "CLI read loop")
    for name, root, guard, maximum in [
        ("load_config", "repo_root if production else None", f"production and {PRIVATE}", "MAX_CONFIG_BYTES"),
        ("read_secret_token_file", "None", PRIVATE, "65536"),
    ]:
        match_body(body(client, name), f"""
            fd, opened = _open_regular_nofollow(path, repo_root={root})
            try:
                if {guard}:
                    raise
                raw = _read_complete(fd, maximum={maximum})
                after = os.fstat(fd)
                if identity(opened) != identity(after):
                    raise
            finally:
                os.close(fd)
        """, name, prefix=True)
    match_body(check_open(body(console, "read_signer_config_secure"), signer=True), f"""
        try:
            opened = os.fstat(fd)
            if _file_identity(before) != _file_identity(opened):
                raise
            if production and {PRIVATE}:
                raise
            with os.fdopen(fd, "rb", closefd=False) as handle:
                raw = handle.read(1048577)
            if len(raw) > 1048576:
                raise
            after = os.fstat(fd)
            if _file_identity(opened) != _file_identity(after):
                raise
        finally:
            os.close(fd)
    """, "read_signer_config_secure", prefix=True)


if __name__ == "__main__":
    check(*(ast.parse((HERE / name).read_text(encoding="utf-8"), filename=name)
            for name in ("secure_client_config.py", "serve_contract_console.py")))
    print("Checked file identity and bounded read paths for client, signer and token files")
