"""Reserve local acceptance ports across bootstrap, native replay, and teardown."""

import re
import sqlite3
import sys
import tomllib
from itertools import chain
from pathlib import Path


def configured_ports(root):
    """Generated stop.sh removes these PID files only after stopping its peers."""
    # Ordinary localnets live directly under tmp. Isolated runs own a
    # private parent directory with the generated peer files in network/.
    for pid in chain(root.glob("*/peer[0-9]*.pid"), root.glob("*/network/peer[0-9]*.pid")):
        if not re.fullmatch(r"peer[0-9]+", pid.stem):
            continue
        try:
            with pid.with_suffix(".toml").open("rb") as config_file:
                config = tomllib.load(config_file)
        except FileNotFoundError:
            continue
        for section in ("torii", "network"):
            address = config[section]["address"]
            yield int(address.rsplit(":", 1)[1].split("#", 1)[0])


def main(action, run, *bounds):
    run = Path(run).resolve()
    # The reserved parent owns its port ranges throughout peer generation.
    database = run.parent / ".isolated-port-reservations.sqlite3"
    if action == "release" and not database.exists():
        return 0
    with sqlite3.connect(database, timeout=30) as connection:
        connection.execute("BEGIN IMMEDIATE")
        connection.execute(
            "CREATE TABLE IF NOT EXISTS reservations (port INTEGER PRIMARY KEY, owner TEXT NOT NULL)"
        )
        if action == "release":
            connection.execute("DELETE FROM reservations WHERE owner = ?", (str(run),))
            return 0
        api, p2p, peers = map(int, bounds)
        ports = {base + offset for base in (api, p2p) for offset in range(peers)}
        if not ports.isdisjoint(configured_ports(run.parent)):
            return 1
        if not ports.isdisjoint(port for (port,) in connection.execute("SELECT port FROM reservations")):
            return 1
        connection.executemany(
            "INSERT INTO reservations (port, owner) VALUES (?, ?)", [(port, str(run)) for port in ports]
        )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(*sys.argv[1:]))
    except (OSError, KeyError, ValueError, IndexError, sqlite3.Error) as error:
        print(f"could not inspect isolated port reservations: {error}", file=sys.stderr)
        sys.exit(2)
