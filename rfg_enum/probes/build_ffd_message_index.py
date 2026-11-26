"""Build a small, derived two-label quotient of the refined assembly index.

The source index is read one configuration at a time.  The output contains
only structural keys and seven-component colored messages, so no process
needs to retain an archived degree-multiset table during a tower evaluation.
This is a cache of an exact linear projection, not stored OEIS sequence terms.
"""

import argparse
import marshal
import os
from pathlib import Path
import sqlite3
import sys
import time
import zlib

from open_degree_packed import ZERO, asm_atom


def projected(source_table):
    out = {}
    for (dk, exm, rin, rdk, ms), weight in source_table.items():
        key = (dk, exm, rin, rdk,
               sum(rf for _degree, rf in ms))
        atom = asm_atom(ms)
        old = out.get(key, ZERO)
        out[key] = tuple(old[i] + weight * atom[i] for i in range(7))
    return {key: vec for key, vec in out.items() if any(vec)}


def build(source, target, extra_configs=()):
    source = Path(source).resolve()
    target = Path(target).resolve()
    temporary = target.with_suffix(target.suffix + ".tmp")
    if target.exists() or temporary.exists():
        raise FileExistsError((target, temporary))
    if not source.is_file():
        raise FileNotFoundError(source)
    src = sqlite3.connect("file:%s?mode=ro" % source, uri=True)
    dest = sqlite3.connect(temporary)
    started = time.perf_counter()
    try:
        fmt = src.execute(
            "SELECT value FROM metadata WHERE name='format'").fetchone()
        if fmt != ("zlib-compressed-marshal-v1",):
            raise ValueError(("unsupported source format", fmt))
        digest = src.execute(
            "SELECT value FROM metadata WHERE name='source_sha256'")\
            .fetchone()[0]
        dest.execute("PRAGMA journal_mode=OFF")
        dest.execute("PRAGMA synchronous=OFF")
        dest.execute("CREATE TABLE metadata (name TEXT PRIMARY KEY, value TEXT)")
        dest.execute(
            "CREATE TABLE tables (c INTEGER, ff INTEGER, embits INTEGER, "
            "rflag INTEGER, payload BLOB NOT NULL, "
            "PRIMARY KEY (c,ff,embits,rflag)) WITHOUT ROWID")
        count = 0
        old_rows = 0
        new_rows = 0
        for c, ff, emb, rf, payload in src.execute(
                "SELECT c,ff,embits,rflag,payload FROM tables"):
            original = marshal.loads(zlib.decompress(payload))
            compact = projected(original)
            old_rows += len(original)
            new_rows += len(compact)
            dest.execute(
                "INSERT INTO tables VALUES (?,?,?,?,?)",
                (c, ff, emb, rf,
                 zlib.compress(marshal.dumps(compact), level=6)))
            count += 1
            if count % 100 == 0:
                dest.commit()
                print("projected", count, "tables", old_rows,
                      "to", new_rows, "rows", flush=True)
        if extra_configs:
            sys.path.insert(0, str(source.parent.parent))
            from rfg_enum import core
            for config in extra_configs:
                c, ff, emb, rf = config
                exists = src.execute(
                    "SELECT 1 FROM tables WHERE c=? AND ff=? AND "
                    "embits=? AND rflag=?", config).fetchone()
                if exists:
                    raise ValueError(("already archived", config))
                original = core._ffd_asm(*config)
                compact = projected(original)
                old_rows += len(original)
                new_rows += len(compact)
                dest.execute(
                    "INSERT INTO tables VALUES (?,?,?,?,?)",
                    (*config, zlib.compress(
                        marshal.dumps(compact), level=6)))
                count += 1
                print("frontier config", config, len(original),
                      "to", len(compact), "rows", flush=True)
        dest.executemany("INSERT INTO metadata VALUES (?,?)", [
            ("source_sha256", digest),
            ("source_index", source.name),
            ("table_count", str(count)),
            ("format", "zlib-compressed-marshal-colored2-v1"),
            ("fiber_weights", "W2=1,W3=15"),
            ("extra_configs", ";".join(
                ",".join(map(str, config))
                for config in extra_configs)),
        ])
        dest.commit()
    finally:
        src.close()
        dest.close()
    os.replace(temporary, target)
    print("wrote", target, target.stat().st_size, "bytes", count,
          "tables", "elapsed", round(time.perf_counter()-started, 2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source")
    parser.add_argument("target")
    parser.add_argument("--extra-config", action="append", default=[],
                        help="non-archived exact assembly key c,ff,embits,rflag")
    parser.add_argument("--boundary-width", type=int,
                        help="add the exact (c,width-c,0,0) boundary family")
    args = parser.parse_args()
    extras = []
    for item in args.extra_config:
        config = tuple(int(value) for value in item.split(","))
        if len(config) != 4:
            parser.error("--extra-config requires four comma-separated ints")
        extras.append(config)
    if args.boundary_width is not None:
        if args.boundary_width < 0:
            parser.error("--boundary-width must be nonnegative")
        extras.extend((c, args.boundary_width - c, 0, 0)
                      for c in range(args.boundary_width + 1))
    if len(extras) != len(set(extras)):
        parser.error("duplicate extra configuration")
    build(args.source, args.target, extras)
