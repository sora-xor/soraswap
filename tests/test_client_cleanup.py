"""Synthetic, offline conformance tests for secret-file cleanup."""
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from typing import NamedTuple
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_client_cleanup as proof
import secure_client_config as client
from lean_test_support import build_lean_modules


class Stamp(NamedTuple):
    st_ino: int
    st_dev: int = 9
    st_uid: int = 42
    st_gid: int = 21
    st_mode: int = stat.S_IFREG | 0o600
    st_nlink: int = 1
    st_size: int = 7
    st_mtime_ns: int = -4
    st_ctime_ns: int = 13

    def lean(self):
        fields = (self.st_dev, self.st_ino, self.st_uid, self.st_gid, stat.S_IFMT(self.st_mode),
                  stat.S_IMODE(self.st_mode), self.st_nlink, self.st_size, self.st_mtime_ns, self.st_ctime_ns)
        return "⟨" + ", ".join(map(str, fields)) + "⟩"


class Sample(NamedTuple):
    name: str
    suffix: tuple[int, int] | None
    before: Stamp
    opened: Stamp
    after: Stamp

    def lean(self):
        suffix = "none" if self.suffix is None else f"some {self.suffix}"
        return f"⟨{json.dumps(self.name)}, {suffix}, {self.before.lean()}, {self.opened.lean()}, {self.after.lean()}⟩"


def sample(ino, **attributes):
    stamp = Stamp(ino, **attributes)
    return Sample(f"stage.d9.i{ino}", (9, ino), stamp, stamp, stamp)


DIR = sample(11, st_mode=stat.S_IFDIR | 0o700, st_nlink=2)
A, B, C = map(sample, (24, 57, 39))


def variants(s):
    yield s
    yield s._replace(name="no-suffix", suffix=None)
    yield s._replace(name=s.name + "\n", suffix=None)
    yield s._replace(name=s.name + ".d9.i99", suffix=(9, 99))
    yield s._replace(name=s.name.replace(".d9", ".d９"), suffix=None)
    yield s._replace(name=s.name.replace(".d9", ".d8"), suffix=(8, s.opened.st_ino))
    for field in Stamp._fields:
        altered = s.opened._replace(**{field: getattr(s.opened, field) + 1})
        for part in ("before", "opened", "after"):
            yield s._replace(**{part: altered})
        yield s._replace(before=altered, opened=altered, after=altered)
    for kind in (stat.S_IFLNK, stat.S_IFIFO, stat.S_IFDIR, stat.S_IFREG):
        altered = s.opened._replace(st_mode=kind | stat.S_IMODE(s.opened.st_mode))
        yield s._replace(before=altered, opened=altered, after=altered)
        yield s._replace(after=altered)
    for extra in (stat.S_IRGRP, stat.S_ISUID):
        altered = s.opened._replace(st_mode=s.opened.st_mode | extra)
        yield s._replace(before=altered, opened=altered, after=altered)


def evaluate(rows):
    build_lean_modules("SoraSwap.ClientCleanup")
    program = """import SoraSwap.ClientCleanup
open SoraSwap.ClientCleanup.Projection
def one (s : Sample) := if single 42 s then [s.name] else []
def many (d : Sample) (es : List Sample) :=
  let plan := cleanup 42 d es
  plan.unlinks.map Sample.name ++ if plan.rmdir then [d.name] else []
"""
    names = {}
    calls = []
    for target, entries in rows:
        for item in [target, *(entries or [])]:
            if item not in names:
                names[item] = f"input{len(names)}"
                program += f"def {names[item]} : Sample := {item.lean()}\n"
        if entries is None:
            calls.append("one " + names[target])
        else:
            calls.append(f"many {names[target]} [" + ", ".join(names[e] for e in entries) + "]")
    program += "#eval [" + ",\n".join(calls) + "]\n"
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input=program, text=True, capture_output=True)
    if result.returncode:
        raise AssertionError(result.stdout[:1200] + result.stderr)
    return json.loads(result.stdout)


class ClientCleanup(unittest.TestCase):
    def observe(self, root, entries=None, *, fail=None):
        """Run the helpers with a descriptor table isolated from the real filesystem."""
        children = {e.name: e for e in entries or []}
        samples = {root.name: root, **children}
        snapshots = {name: iter((s.before, s.after)) for name, s in samples.items()}
        live, events = {}, []

        def open_file(name, flags, *, dir_fd=None):
            directory = name == root.name and entries is not None
            self.assertEqual(flags, 1 | 2 | (8 if directory else 4))
            if name in children:
                self.assertEqual(live[dir_fd], root)
            else:
                self.assertIsNone(dir_fd)
            fd = 10 + len(live)
            live[fd] = samples[name]
            return fd

        def relative_stat(name, *, dir_fd, follow_symlinks):
            self.assertFalse(follow_symlinks)
            self.assertEqual(live[dir_fd], root)
            return next(snapshots[name])

        def unlink(name, *, dir_fd=None):
            if entries is not None:
                self.assertEqual(live, {dir_fd: root})
                self.assertIn(name, children)
            else:
                self.assertEqual(list(live.values()), [root])
                self.assertIsNone(dir_fd)
            events.append(name)
            if name == fail:
                raise OSError("synthetic failure")

        def rmdir(name):
            self.assertFalse(live)
            self.assertEqual(name, root.name)
            events.append(name)

        fs = SimpleNamespace(O_RDONLY=0, O_NOFOLLOW=1, O_CLOEXEC=2, O_NONBLOCK=4, O_DIRECTORY=8,
                             geteuid=lambda: 42, open=open_file, close=live.pop, stat=relative_stat,
                             lstat=lambda name: next(snapshots[name]), fstat=lambda fd: live[fd].opened,
                             listdir=lambda fd: list(children) if live[fd] == root else None,
                             unlink=unlink, rmdir=rmdir)
        with patch.object(client, "os", fs):
            try:
                if entries is None:
                    client.unlink_owned_file(root.name)
                else:
                    client.cleanup_owned_directory(root.name)
            except client.ConfigError:
                self.assertNotIn(root.name, events)
            except OSError:
                self.assertIsNotNone(fail)
                self.assertEqual(events[-1], fail)
            else:
                self.assertEqual(events[-1], root.name)
        self.assertFalse(live)
        return events

    def test_offline_conformance(self):
        rows = [(s, None) for s in variants(B)] + [(DIR, [])]
        rows.extend((d, [A, B, C]) for d in variants(DIR))
        rows.extend((DIR, [A, s, C]) for s in variants(B))
        rows.extend((DIR, [A, B, s]) for s in variants(C))
        results = evaluate(rows)
        self.assertEqual(len(results), len(rows))
        for row, expected in zip(rows, results):
            with self.subTest(row=row):
                self.assertEqual(self.observe(*row), expected)

    def test_foreign_uid_and_invalid_suffix_prevent_cleanup(self):
        foreign = sample(57, st_uid=41)
        self.assertEqual(self.observe(foreign), [])
        self.assertEqual(self.observe(sample(11, st_mode=stat.S_IFDIR | 0o700, st_uid=41), [A]), [])
        self.assertEqual(self.observe(DIR, [A, C, foreign]), [])
        self.assertEqual(self.observe(DIR, [A, B._replace(name=B.name + "\n")]), [])
        self.assertEqual(self.observe(A._replace(name=A.name + "\n")), [])

    def test_generated_names_and_strict_end_of_string(self):
        with tempfile.TemporaryDirectory() as temporary, patch.dict(os.environ, TMPDIR=temporary):
            folder = client.create_owned_directory(family="cleanup-test")
            secret = client.create_owned_file(b"fixture", family="cleanup-test", directory=folder)
            moved = Path(secret).rename(secret + "\n")
            with self.assertRaises(client.ConfigError):
                client.unlink_owned_file(str(moved))
            with self.assertRaises(client.ConfigError):
                client.cleanup_owned_directory(folder)
            self.assertEqual(moved.read_bytes(), b"fixture")
            moved.rename(secret)
            client.cleanup_owned_directory(folder)
            self.assertFalse(Path(folder).exists())
            # Missing generated paths are tolerated and cannot trigger removal.
            client.unlink_owned_file(secret)
            client.cleanup_owned_directory(folder)

    def test_late_failures_and_directory_changes(self):
        self.assertEqual(self.observe(A), [A.name])
        self.assertEqual(self.observe(DIR, [A, B, C]), [A.name, B.name, C.name, DIR.name])
        late = B._replace(after=B.after._replace(st_ino=59))
        self.assertEqual(self.observe(DIR, [A, late, C]), [A.name])
        self.assertEqual(self.observe(DIR, [A, B, C], fail=B.name), [A.name, B.name])
        changed = DIR._replace(after=DIR.after._replace(st_gid=33))
        self.assertEqual(self.observe(changed, [A, B]), [A.name, B.name])
        smaller = DIR._replace(after=DIR.after._replace(st_size=1, st_ctime_ns=337))
        self.assertEqual(self.observe(smaller, [A]), [A.name, DIR.name])

    def test_reject_correspondence_drift(self):
        client_source, model = proof.CLIENT.read_text(), proof.MODEL.read_text()
        proof.check(client_source, model)
        for old, new in (
            (r"\Z", "$"),
            ("metadata.st_ctime_ns,", "metadata.st_mtime_ns,"),
            ("or opened.st_uid != os.geteuid()\n            or identity(before)", "or identity(before)"),
            ("or entry_opened.st_uid != os.geteuid()", "or False"),
            ("or current.st_uid != os.geteuid()", "or False"),
            ("identity(opened) != identity(after)", "False"),
            ("for entry in validated:", "for entry in entries[:-1]:"),
            ("entry_fd = os.open(", "entry_fd = other("),
            ("or current.st_nlink != 1", "or current.st_nlink > 2"),
            ("current = os.stat(entry, dir_fd=directory_fd, follow_symlinks=False)", "current = entry_opened"),
            ("os.unlink(entry, dir_fd=directory_fd)", "os.unlink(entry)"),
            ("after.st_gid,", "after.st_uid,"),
            ("os.rmdir(path)", "os.rmdir(entry)"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, client_source)
                with self.assertRaises(ValueError):
                    proof.check(client_source.replace(old, new), model)
        for old, new in (
            ("s.opened.mode = 448", "s.opened.mode = 511"),
            ("s.opened.uid = user", "True"),
            ("s.opened = s.after", "s.opened = s.before"),
            ("s.after.kind = 32768", "True"),
            ("entries.takeWhile", "entries.filter"),
            ("entries.all (file user)", "true"),
            ("entries.all (recheck user)", "true"),
            ("&& stable d", "&& true"),
        ):
            with self.subTest(old=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(client_source, model.replace(old, new))


if __name__ == "__main__":
    unittest.main()
