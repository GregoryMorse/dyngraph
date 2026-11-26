"""Status-preserving inventory migration after an approved manuscript revision.

`inventory.py --refresh` resets every row of a changed paper to open.  After a reviewed revision of
the manuscripts (ROUND_PLAN M14, decision U4) use this instead:

  python -I verify/migrate_sources.py OLD_RED.tex OLD_IRRED.tex                # report only
  python -I verify/migrate_sources.py OLD_RED.tex OLD_IRRED.tex --decisions D.json --write

1. The inline line ranges in scope.py (EXTRAS) are remapped from the old manuscript to the current
   one by a line diff (an edited first/last line maps to the start/end of its replacement).
2. The inventory is recomputed.  A row whose statement text and proof hash are byte-identical to
   the old row keeps its progress (status, roots, review, remaining) unchanged.
3. Every other row needs an explicit entry in the decisions file:
     {"<id>": {"status": ..., "statement_review": ..., "remaining_append": "...",
               "proof_roots_add": [...]}}
   (any claims.json field may also be set directly; fields not given keep their old values).
   A row that no longer exists in the manuscript needs {"<id>": {"remove": "<reason>"}}.  Without a decision for every changed row nothing is
   written.  The old and new texts of changed rows are printed for the review.
"""
from __future__ import annotations

import argparse
import difflib
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import inventory  # noqa: E402

SCOPE = HERE / "scope.py"


def line_map(old: list[str], new: list[str]):
  first, last = {}, {}
  for tag, i1, i2, j1, j2 in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
    for k in range(i1, i2):
      if tag == "equal":
        first[k + 1] = last[k + 1] = j1 + (k - i1) + 1
      else:  # replace or delete
        first[k + 1] = min(j1 + 1, len(new))
        last[k + 1] = max(j2, 1)
  return first, last


def remap_scope(old_sources: dict[str, Path]) -> tuple[str, list[str]]:
  maps = {}
  for paper, rel in inventory.PAPERS.items():
    old = old_sources[paper].read_text(encoding="utf-8").splitlines(keepends=True)
    new = (inventory.REPO / rel).read_text(encoding="utf-8").splitlines(keepends=True)
    maps[paper] = line_map(old, new)
  text = SCOPE.read_text(encoding="utf-8")
  out, paper, inside, moved = [], None, False, []
  for line in text.splitlines(keepends=True):
    if line.startswith("EXTRAS = {"):
      inside = True
    elif inside and line.startswith("}"):
      inside = False
    if inside:
      m = re.match(r'^ "(red|irred)": \[', line)
      if m:
        paper = m.group(1)
      m = re.match(r'^(  \("[^"]+",)(\d+),(\d+)(,.*)$', line, re.S)
      if m and paper:
        a, b = int(m.group(2)), int(m.group(3))
        fa, lb = maps[paper][0].get(a, a), maps[paper][1].get(b, b)
        if (fa, lb) != (a, b):
          moved.append(f"{paper}:{m.group(1).strip()[2:-2]} {a}-{b} -> {fa}-{lb}")
        line = f"{m.group(1)}{fa},{lb}{m.group(4)}"
    out.append(line)
  return "".join(out), moved


def main():
  ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
  ap.add_argument("old_red", type=Path)
  ap.add_argument("old_irred", type=Path)
  ap.add_argument("--decisions", type=Path)
  ap.add_argument("--write", action="store_true")
  args = ap.parse_args()
  scope_text, moved = remap_scope({"red": args.old_red, "irred": args.old_irred})
  print(f"{len(moved)} inline ranges moved")
  for item in moved:
    print("  " + item)
  original_scope = SCOPE.read_text(encoding="utf-8")
  SCOPE.write_text(scope_text, encoding="utf-8")
  try:
    import importlib, scope
    importlib.reload(scope)
    for name in ("EXTRAS", "PLANS", "PARTIAL", "PHASES", "DEPENDENCIES"):
      setattr(inventory, name, getattr(scope, name))
    fresh = inventory.inventory()
  finally:
    if not args.write:
      SCOPE.write_text(original_scope, encoding="utf-8")
  data = json.loads(inventory.CLAIMS.read_text(encoding="utf-8-sig"))
  old = {r["id"]: r for r in data["claims"]}
  decisions = json.loads(args.decisions.read_text(encoding="utf-8")) if args.decisions else {}
  keys = ("status", "proof_roots", "statement_review", "remaining")
  changed, missing = [], []
  for r in fresh["claims"]:
    prev = old.get(r["id"])
    if prev is None:
      # A new row (for example a float split out of an existing algorithm) starts from the fresh
      # inventory defaults and is accepted only with an explicit decision, applied like any other.
      if r["id"] not in decisions:
        missing.append(r["id"] + " (new row)")
        continue
      print(f"\n=== {r['id']} new row")
      r.update({k: v for k, v in inventory.new_progress(r).items() if k not in r})
      dec = dict(decisions[r["id"]])
      note = dec.pop("remaining_append", None)
      roots = dec.pop("proof_roots_add", [])
      r.update(dec)
      if note:
        r["remaining"] = (r.get("remaining", "").rstrip() + " " + note).strip()
      r["proof_roots"] = r["proof_roots"] + [x for x in roots if x not in r["proof_roots"]]
      if r["status"] == "verified" and (not r["proof_roots"] or r["statement_review"] != "exact"):
        missing.append(r["id"] + " (new row: verified needs roots and exact review)")
      continue
    same = prev["source_text"] == r["source_text"] and prev["proof_sha256"] == r["proof_sha256"]
    r.update({k: prev[k] for k in keys})
    if same:
      continue
    changed.append(r["id"])
    print(f"\n=== {r['id']} ({prev['status']}) changed")
    for d in difflib.unified_diff(prev["source_text"].splitlines(), r["source_text"].splitlines(), "old", "new", lineterm="", n=1):
      print("   " + d)
    if prev["proof_sha256"] != r["proof_sha256"]:
      print("   (proof text changed)")
    if r["id"] in decisions:
      dec = dict(decisions[r["id"]])
      note = dec.pop("remaining_append", None)
      roots = dec.pop("proof_roots_add", [])
      r.update(dec)
      if note:
        r["remaining"] = (r["remaining"].rstrip() + " " + note).strip()
      r["proof_roots"] = r["proof_roots"] + [x for x in roots if x not in r["proof_roots"]]
    else:
      missing.append(r["id"])
  gone = set(old) - {r["id"] for r in fresh["claims"]}
  for g in sorted(gone):
    dec = decisions.get(g)
    if dec and dec.get("remove"):
      print(f"\n=== {g} ({old[g]['status']}) removed: {dec['remove']}")
    else:
      missing.append(g + " (row removed)")
  print(f"\n{len(changed)} changed rows; {len(missing)} without a decision: {missing}")
  if not args.write:
    return 0
  if missing:
    SCOPE.write_text(original_scope, encoding="utf-8")
    print("Nothing written: every changed row needs a decision.", file=sys.stderr)
    return 1
  inventory.CLAIMS.write_text(json.dumps(fresh, indent=2, ensure_ascii=True) + "\n", encoding="utf-8")
  for name, content in inventory.render(fresh).items():
    (inventory.HERE / name).write_text(content, encoding="utf-8")
  print("claims.json, ledgers and scope.py written.")
  return 0


if __name__ == "__main__":
  raise SystemExit(main())
