#!/usr/bin/env python3
"""Build the lazy SQLite index for ``ffd_asm_tables.json``.

The large JSON remains the canonical, human-portable cache.  This derived
index stores each top-level configuration as an independently compressed
blob so production moment workers can load only the configurations they use.
Run from any directory; output is written atomically next to this script.
"""

from __future__ import annotations

import hashlib
import ast
import json
import marshal
import os
from pathlib import Path
import sqlite3
import zlib


HERE = Path(__file__).resolve().parent
SOURCE = HERE / "ffd_asm_tables.json"
TARGET = HERE / "ffd_asm_tables.sqlite3"


def main() -> None:
    digest = hashlib.sha256()
    with SOURCE.open("rb") as stream:
        while block := stream.read(1 << 20):
            digest.update(block)
    with SOURCE.open(encoding="utf-8") as stream:
        tables = json.load(stream)

    temporary = TARGET.with_suffix(TARGET.suffix + ".tmp")
    if temporary.exists():
        temporary.unlink()
    conn = sqlite3.connect(temporary)
    try:
        conn.execute("PRAGMA journal_mode=OFF")
        conn.execute("PRAGMA synchronous=OFF")
        conn.execute("CREATE TABLE metadata (name TEXT PRIMARY KEY, value TEXT)")
        conn.execute("CREATE TABLE tables ("
                     "c INTEGER, ff INTEGER, embits INTEGER, rflag INTEGER, "
                     "payload BLOB NOT NULL, "
                     "PRIMARY KEY (c, ff, embits, rflag)) WITHOUT ROWID")
        rows = []
        for text_key, value in tables.items():
            key = tuple(int(part) for part in text_key.split(","))
            if len(key) != 4:
                raise ValueError(f"bad table key: {text_key!r}")
            parsed = {ast.literal_eval(inner_key): int(inner_value)
                      for inner_key, inner_value in value.items()}
            payload = marshal.dumps(parsed)
            rows.append((*key, zlib.compress(payload, level=9)))
        conn.executemany("INSERT INTO tables VALUES (?,?,?,?,?)", rows)
        conn.executemany("INSERT INTO metadata VALUES (?,?)", [
            ("source", SOURCE.name),
            ("source_sha256", digest.hexdigest()),
            ("table_count", str(len(rows))),
            ("format", "zlib-compressed-marshal-v1"),
        ])
        conn.commit()
    finally:
        conn.close()
    os.replace(temporary, TARGET)
    print(f"wrote {TARGET}: {len(rows)} tables, {TARGET.stat().st_size} bytes, "
          f"source sha256={digest.hexdigest()}")


if __name__ == "__main__":
    main()
