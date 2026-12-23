# SPDX-License-Identifier: Apache-2.0
"""Run a proof process under a limit on the physical memory of its whole process tree.

`lean -M` counts only what Lean's own allocator hands out. A kernel search that starts
from an outdated instruction address can grow far beyond that limit, fill the swap space
and then the disk. Measure the processes from outside instead. The measure includes
compressed and swapped pages, so memory pressure cannot hide the growth.
"""
import ctypes
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

LIMIT = 16 << 30


def footprint(pid: int) -> int:
    """Bytes held by one process, or zero once it has ended."""
    if sys.platform == "darwin":
        # rusage_info_v2 starts with a 16-byte UUID. ri_phys_footprint is its eighth counter.
        info = (ctypes.c_uint64 * 64)()
        call = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pid_rusage
        return info[9] if call(pid, 2, ctypes.byref(info)) == 0 else 0
    try:
        rows = Path(f"/proc/{pid}/status").read_text().splitlines()
    except OSError:
        return 0
    return sum(int(row.split()[1]) << 10 for row in rows if row.startswith(("VmRSS:", "VmSwap:")))


def tree(root: int) -> list[int]:
    """The process and all its living descendants."""
    listing = subprocess.run(["ps", "-A", "-o", "pid=,ppid="], text=True, check=True,
                             stdout=subprocess.PIPE).stdout
    children: dict[int, list[int]] = {}
    for row in listing.splitlines():
        pid, parent = map(int, row.split())
        children.setdefault(parent, []).append(pid)
    found = [root]
    for pid in found:
        found.extend(children.get(pid, ()))
    return found


def stop(root: int) -> None:
    for pid in tree(root):
        try:
            os.kill(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass


def run(command: list[str], *, limit: int = LIMIT, interval: float = 0.5, **options) -> None:
    """Raise MemoryError above the limit and CalledProcessError on a failed command."""
    with subprocess.Popen(command, **options) as child:
        try:
            while child.poll() is None:
                used = sum(map(footprint, tree(child.pid)))
                if used > limit:
                    raise MemoryError(f"stopped at {used >> 20} MB: {' '.join(command)}")
                time.sleep(interval)
        except BaseException:
            if child.poll() is None:
                stop(child.pid)
            raise
    if child.returncode:
        raise subprocess.CalledProcessError(child.returncode, command)
