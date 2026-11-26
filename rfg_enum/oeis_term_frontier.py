"""Report the cached OEIS A-line frontier without running enumerations."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from .core import OEIS_PROPOSALS


def _data_prefix(values, maxchars=260):
  terms = []
  line = ""
  for value in values:
    candidate = str(value) if not terms else line + ", " + str(value)
    if len(candidate) > maxchars and terms:
      break
    terms.append(value)
    line = candidate
  return terms, line


def frontier_rows(maxchars=260):
  path = Path(__file__).with_name("sequence_data.json")
  families = json.loads(path.read_text(encoding="utf-8"))["families"]
  rows = []
  for proposal in OEIS_PROPOSALS:
    record = families[proposal["key"]]
    stored = record["terms"]
    terms, line = _data_prefix(stored, maxchars)
    # A prefix is complete when another cached term exists beyond the DATA
    # window.  With no spare term, require the usual 240-character floor.
    full = len(terms) < len(stored) or len(line) >= min(240, maxchars)
    rows.append({
        "key": proposal["key"],
        "oeis_id": proposal.get("oeis_id", ""),
        "terms": len(terms),
        "stored": len(stored),
        "chars": len(line),
        "full": full,
    })
  return rows


def main(argv=None):
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument("--short-only", action="store_true")
  parser.add_argument("--maxchars", type=int, default=260)
  args = parser.parse_args(argv)
  rows = frontier_rows(args.maxchars)
  for row in rows:
    if args.short_only and row["full"]:
      continue
    print("{key:48} {terms:2}/{stored:2} terms {chars:3} chars {state:5} {oeis_id}"
          .format(state="FULL" if row["full"] else "SHORT", **row))
  short = sum(not row["full"] for row in rows)
  print("SUMMARY full={} short={} total={}".format(
      len(rows) - short, short, len(rows)))


if __name__ == "__main__":
  main()
