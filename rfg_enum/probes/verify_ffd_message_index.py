"""Independently verify sampled colored assembly index tables.

The candidate index is compared against the original refined index using
the generic two-label message algebra, not the builder's packed atom code.
"""

import argparse
import marshal
from pathlib import Path
import sqlite3
import sys
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core
from open_degree_moment_quotient import message_for_bins
from open_degree_packed import from_generic, ZERO


def load(conn, key):
    row = conn.execute(
        "SELECT payload FROM tables WHERE c=? AND ff=? AND embits=? "
        "AND rflag=?", key).fetchone()
    return None if row is None else marshal.loads(zlib.decompress(row[0]))


def independent_projection(original):
    out = {}
    for (dk, exm, rin, rdk, fm), weight in original.items():
        opened = tuple(d for d, rf in fm if rf)
        settled = tuple(d for d, rf in fm if not rf)
        key = (dk, exm, rin, rdk, len(opened))
        atom = from_generic(message_for_bins((opened,), settled))
        old = out.get(key, ZERO)
        out[key] = tuple(old[i] + weight * atom[i] for i in range(7))
    return {key: vec for key, vec in out.items() if any(vec)}


def verify(source, candidate):
    source = Path(source).resolve()
    candidate = Path(candidate).resolve()
    src = sqlite3.connect("file:%s?mode=ro" % source, uri=True)
    dst = sqlite3.connect("file:%s?mode=ro" % candidate, uri=True)
    try:
        source_sha = src.execute(
            "SELECT value FROM metadata WHERE name='source_sha256'")\
            .fetchone()
        target_sha = dst.execute(
            "SELECT value FROM metadata WHERE name='source_sha256'")\
            .fetchone()
        assert source_sha == target_sha
        keys = list(src.execute(
            "SELECT c,ff,embits,rflag FROM tables ORDER BY c,ff,embits,rflag"))
        step = max(1, len(keys) // 24)
        sampled = keys[::step]
        sampled += [(0, 7, 0, 1), (2, 5, 3, 1)]
        rows = 0
        for key in dict.fromkeys(sampled):
            original = load(src, key)
            expected = independent_projection(original)
            actual = load(dst, key)
            assert actual == expected, key
            rows += len(original)
        # Two non-archived width-9 controls: one genuinely populated and one
        # zero table.  Both are recomputed by the original exact recurrence.
        for key in ((0, 8, 0, 0), (1, 7, 0, 0)):
            assert load(src, key) is None
            expected = independent_projection(core._ffd_asm(*key))
            actual = load(dst, key)
            assert actual == expected, key
        print("PASS", len(dict.fromkeys(sampled)),
              "archived configurations", rows, "original rows",
              "plus two exact frontier configurations")
    finally:
        src.close()
        dst.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source")
    parser.add_argument("candidate")
    args = parser.parse_args()
    verify(args.source, args.candidate)
