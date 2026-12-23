#!/usr/bin/env python3
"""Check the reviewed cleanup paths in secure_client_config.py against ClientCleanup.

The Python AST and Lean projection share a closed table of metadata checks.
Trust normal Python name resolution, regex/integer conversion and OS primitives.
This checks the selected helpers and dispatch, not arbitrary filesystem behavior.
"""

import ast
from textwrap import dedent

from check_client_output import check as check_output
from check_privacy import ROOT, function, only

CLIENT = ROOT / "scripts/secure_client_config.py"
MODEL = ROOT / "formal/SoraSwap/ClientCleanup.lean"


def block(nodes, expected, label):
    if list(map(ast.dump, nodes)) != list(map(ast.dump, ast.parse(dedent(expected)).body)):
        raise ValueError(f"review {label} against SoraSwap.ClientCleanup")


def guard(obj, *, directory=False):
    """Pair a disjunction of Python rejection tests with the Lean acceptance predicate."""
    late = obj == "current"
    before = "entry_before" if obj == "entry_opened" else "before"
    expected = "entry_expected" if obj == "entry_opened" else "expected"
    if late:
        expected = "(int(entry_match.group(1)), int(entry_match.group(2)))"
    field = "s.after" if late else "s.opened"
    kind, bits, mode = ("DIR", 16384, 0o700) if directory else ("REG", 32768, 0o600)
    tests = [
        (f"({obj}.st_dev, {obj}.st_ino) != {expected}",
         f"s.suffix = some ({field}.dev, {field}.ino)"),
        (f"not stat.S_IS{kind}({obj}.st_mode)", f"{field}.kind = {bits}"),
        (f"stat.S_IMODE({obj}.st_mode) != {mode}", f"{field}.mode = {mode}"),
    ]
    if not directory:
        tests.append((f"{obj}.st_nlink != 1", f"{field}.nlink = 1"))
    tests.append((f"{obj}.st_uid != os.geteuid()", f"{field}.uid = user"))
    if not late:
        tests.append((f"identity({before}) != identity({obj})", "s.before = s.opened"))
    deny = " or ".join(test for test, _ in tests[1:])
    if late:
        deny = "(" + deny + ")"
    accept = " ∧ ".join(expr for _, expr in tests[:2]) + " ∧\n    " + \
        " ∧ ".join(expr for _, expr in tests[2:])
    return tests[0][0] + " or " + deny, f"decide ({accept})"


def projection(client):
    # Also bind the full dispatch, the name generated at publication and the
    # final output check used in ClientCleanup.published_file.
    check_output(client)
    module = ast.parse(client)
    suffix = "OWNED_SUFFIX_RE"
    protected = {suffix, "identity", "unlink_owned_file", "cleanup_owned_directory"}
    writes = [n.id for n in ast.walk(module) if isinstance(n, ast.Name)
              and isinstance(n.ctx, (ast.Store, ast.Del)) and n.id in protected]
    if writes != [suffix]:
        raise ValueError("review cleanup name binding")
    assignment = only((n for n in module.body if isinstance(n, ast.Assign)
                       and any(isinstance(t, ast.Name) and t.id == suffix for t in n.targets)), suffix)
    block([assignment], r'OWNED_SUFFIX_RE = re.compile(r"\.d([0-9]+)\.i([0-9]+)\Z")', suffix)
    block([function(module, "identity")], """
        def identity(metadata: os.stat_result) -> tuple[int, ...]:
            return (metadata.st_dev, metadata.st_ino, metadata.st_uid, metadata.st_gid,
                    stat.S_IFMT(metadata.st_mode), stat.S_IMODE(metadata.st_mode),
                    metadata.st_nlink, metadata.st_size, metadata.st_mtime_ns, metadata.st_ctime_ns)
    """, "cleanup identity")
    single, file_gate = guard("opened")
    entry, entry_gate = guard("entry_opened")
    if entry_gate != file_gate:
        raise ValueError("review shared file checks")
    directory, directory_gate = guard("opened", directory=True)
    current, recheck_gate = guard("current")
    read = 'os.O_RDONLY | nofollow | getattr(os, "O_CLOEXEC", 0)'
    flags = read + ' | getattr(os, "O_NONBLOCK", 0)'
    block([function(module, "unlink_owned_file")], f"""
        def unlink_owned_file(path: str) -> None:
            match = OWNED_SUFFIX_RE.search(path)
            if not match:
                raise ConfigError("refusing to unlink a file without an owned identity suffix")
            expected = (int(match.group(1)), int(match.group(2)))
            nofollow = getattr(os, "O_NOFOLLOW", 0)
            try:
                before = os.lstat(path)
                fd = os.open(path, {flags})
            except FileNotFoundError:
                return
            except OSError as exc:
                raise ConfigError("owned file could not be opened for cleanup") from exc
            try:
                opened = os.fstat(fd)
                if {single}:
                    raise ConfigError("refusing to unlink a replaced or multiply-linked owned file")
                after = os.lstat(path)
                if identity(opened) != identity(after):
                    raise ConfigError("refusing to unlink an owned file whose path identity changed")
                os.unlink(path)
            finally:
                os.close(fd)
    """, "unlink_owned_file")
    block([function(module, "cleanup_owned_directory")], f"""
        def cleanup_owned_directory(path: str) -> None:
            match = OWNED_SUFFIX_RE.search(path)
            if not match:
                raise ConfigError("refusing to clean a directory without an owned identity suffix")
            expected = (int(match.group(1)), int(match.group(2)))
            nofollow = getattr(os, "O_NOFOLLOW", 0)
            dir_flags = {read} | getattr(os, "O_DIRECTORY", 0)
            try:
                before = os.lstat(path)
                directory_fd = os.open(path, dir_flags)
            except FileNotFoundError:
                return
            except OSError as exc:
                raise ConfigError("owned secret directory could not be opened for cleanup") from exc
            try:
                opened = os.fstat(directory_fd)
                if {directory}:
                    raise ConfigError("refusing to clean a replaced owned secret directory")
                entries = os.listdir(directory_fd)
                validated: list[str] = []
                for entry in entries:
                    entry_match = OWNED_SUFFIX_RE.search(entry)
                    if not entry_match:
                        raise ConfigError("owned secret directory contains an unowned entry")
                    entry_expected = (int(entry_match.group(1)), int(entry_match.group(2)))
                    entry_before = os.stat(entry, dir_fd=directory_fd, follow_symlinks=False)
                    entry_fd = os.open(entry, {flags}, dir_fd=directory_fd)
                    try:
                        entry_opened = os.fstat(entry_fd)
                        if {entry}:
                            raise ConfigError("owned secret directory contains a replaced entry")
                    finally:
                        os.close(entry_fd)
                    validated.append(entry)
                for entry in validated:
                    current = os.stat(entry, dir_fd=directory_fd, follow_symlinks=False)
                    entry_match = OWNED_SUFFIX_RE.search(entry)
                    assert entry_match is not None
                    if {current}:
                        raise ConfigError("owned secret entry changed before cleanup")
                    os.unlink(entry, dir_fd=directory_fd)
                after = os.lstat(path)
                if (opened.st_dev, opened.st_ino, opened.st_uid, opened.st_gid,
                    stat.S_IFMT(opened.st_mode), stat.S_IMODE(opened.st_mode)) != (
                    after.st_dev, after.st_ino, after.st_uid, after.st_gid,
                    stat.S_IFMT(after.st_mode), stat.S_IMODE(after.st_mode)):
                    raise ConfigError("owned secret directory changed before removal")
            finally:
                os.close(directory_fd)
            os.rmdir(path)
    """, "cleanup_owned_directory")
    return f"""namespace Projection

structure Sample where
  name : String
  suffix : Option (Nat × Nat)
  before : Stamp
  opened : Stamp
  after : Stamp

def file (user : Nat) (s : Sample) : Bool :=
  {file_gate}

def single (user : Nat) (s : Sample) : Bool :=
  file user s && decide (s.opened = s.after)

def directory (user : Nat) (s : Sample) : Bool :=
  {directory_gate}

def recheck (user : Nat) (s : Sample) : Bool :=
  {recheck_gate}

def stable (s : Sample) : Bool :=
  decide ((s.opened.dev, s.opened.ino, s.opened.uid, s.opened.gid, s.opened.kind, s.opened.mode) =
          (s.after.dev, s.after.ino, s.after.uid, s.after.gid, s.after.kind, s.after.mode))

structure Plan where
  unlinks : List Sample
  rmdir : Bool

def cleanup (user : Nat) (d : Sample) (entries : List Sample) : Plan :=
  if directory user d && entries.all (file user) then
    ⟨entries.takeWhile (recheck user), entries.all (recheck user) && stable d⟩
  else ⟨[], false⟩

end Projection"""


def check(client, model):
    expected = projection(client)
    if (model.count("namespace Projection") != 1 or model.count("end Projection") != 1
            or "\n" + expected + "\n" not in model):
        raise ValueError("review SoraSwap.ClientCleanup projection")


if __name__ == "__main__":
    check(CLIENT.read_text(), MODEL.read_text())
    print("Checked the secret file and directory cleanup guards, two passes and removal calls.")
