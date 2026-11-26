#!/usr/bin/env python3
"""Report which locally catalogued sequences still need terms for OEIS.

This reads the verified machine catalogue only; it never invokes an
enumerator.  ``data_chars`` is the length of the comma-and-space separated
DATA prefix currently available.  ``next_n`` is the next order whose value
would extend the b-file (and, when the prefix is short, the DATA window).
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
CATALOGUE = ROOT / "rfg_enum" / "sequence_data.json"


def data_prefix(terms: list[int], limit: int) -> tuple[list[int], int]:
    out: list[int] = []
    chars = 0
    for value in terms:
        add = len(str(value)) + (2 if out else 0)
        if out and chars + add > limit:
            break
        out.append(value)
        chars += add
    return out, chars


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true",
                        help="include already assigned OEIS sequences")
    parser.add_argument("--limit", type=int, default=260,
                        help="DATA character budget (default: 260)")
    args = parser.parse_args()

    with CATALOGUE.open(encoding="utf-8") as stream:
        families = json.load(stream)["families"]

    rows = []
    for key, record in families.items():
        if not args.all and record.get("oeis_id"):
            continue
        terms = [int(value) for value in record.get("terms", ())]
        offset = int(record["offset"])
        prefix, chars = data_prefix(terms, args.limit)
        # If one or more stored terms lie beyond the largest prefix fitting
        # the DATA budget, the sequence already has enough material for an
        # OEIS DATA line.  This is deliberately based on the next complete
        # integer, rather than the misleading quantity ``limit - chars``.
        status = "full" if len(prefix) < len(terms) else "open"
        rows.append((key, record.get("oeis_id", "-"), status, offset,
                     len(terms), len(prefix), chars, offset + len(terms)))

    print("key                                              OEIS      state off have fit chars next_n")
    for key, oeis, status, offset, have, fit, chars, next_n in rows:
        print(f"{key:<48} {oeis:<9} {status:<5} {offset:>3} {have:>4} {fit:>3} "
              f"{chars:>5} {next_n:>6}")


if __name__ == "__main__":
    main()
