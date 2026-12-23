# SPDX-License-Identifier: Apache-2.0
"""A proof process and its children stop at the memory limit."""
import os
import subprocess
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import bounded_run

MB = 1 << 20
# Touch every page so that the allocation counts as physical memory.
GROW = "import time\nheld = bytearray(b'x') * (300 << 20)\ntime.sleep(60)\n"
NEST = f"import subprocess, sys\nsubprocess.run([sys.executable, '-c', {GROW!r}])\n"


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


class BoundedRun(unittest.TestCase):
    def test_growth_in_the_process_or_its_child_is_stopped(self):
        for source in (GROW, NEST):
            with self.subTest(source=source):
                seen = []
                original = bounded_run.stop

                def stop(root):
                    seen.extend(bounded_run.tree(root))
                    original(root)

                bounded_run.stop = stop
                try:
                    begin = time.monotonic()
                    with self.assertRaisesRegex(MemoryError, "stopped at"):
                        bounded_run.run([sys.executable, "-c", source], limit=150 * MB, interval=0.05)
                finally:
                    bounded_run.stop = original
                self.assertLess(time.monotonic() - begin, 50)
                self.assertEqual(len(seen), 1 if source is GROW else 2)
                deadline = time.monotonic() + 10
                while any(map(alive, seen)) and time.monotonic() < deadline:
                    time.sleep(0.05)
                self.assertFalse(any(map(alive, seen)))

    def test_small_commands_keep_their_result(self):
        bounded_run.run([sys.executable, "-c", "pass"], interval=0.05)
        with self.assertRaises(subprocess.CalledProcessError) as failed:
            bounded_run.run([sys.executable, "-c", "raise SystemExit(3)"], interval=0.05)
        self.assertEqual(failed.exception.returncode, 3)

    def test_footprint_counts_this_process_and_ignores_ended_ones(self):
        self.assertGreater(bounded_run.footprint(os.getpid()), MB)
        child = subprocess.Popen([sys.executable, "-c", "pass"])
        child.wait()
        self.assertEqual(bounded_run.footprint(child.pid), 0)


if __name__ == "__main__":
    unittest.main()
