"""Offline regression for the complete, cached OEIS A-list display."""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import time
from pathlib import Path


repo = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(repo))

from rfg_enum import core  # noqa: E402


families = json.loads(
    (repo / "rfg_enum" / "sequence_data.json").read_text(encoding="utf-8")
)["families"]


def forbidden_generator(n):
    raise AssertionError("proposal display called a counting generator")


originals = [p["fn"] for p in core.OEIS_PROPOSALS]
for proposal in core.OEIS_PROPOSALS:
    proposal["fn"] = forbidden_generator
output = io.StringIO()
start = time.perf_counter()
try:
    with contextlib.redirect_stdout(output):
        core.print_oeis_proposals()
finally:
    for proposal, original in zip(core.OEIS_PROPOSALS, originals):
        proposal["fn"] = original

elapsed = time.perf_counter() - start
blocks = output.getvalue().split("=" * 78 + "\n")
blocks = [block for block in blocks if block.strip()]
assert len(blocks) == len(core.OEIS_PROPOSALS) == 37
assert "SHORT:" not in output.getvalue()
for proposal, block in zip(core.OEIS_PROPOSALS, blocks):
    assert "KEY     " + proposal["key"] in block
    assert "OFFSET  " + str(proposal["offset"]) in block
    terms, line = core._oeis_data_terms(proposal)
    assert "DATA    " + line in block
    assert "NTERMS  %d terms, %d chars" % (len(terms), len(line)) in block
    cached = families[proposal["key"]]
    assert cached["offset"] == proposal["offset"]
    assert [int(term) for term in terms] == cached["terms"][:len(terms)]
    for comment in proposal["comments"]:
        assert "COMMENT " + comment in block
    if proposal.get("oeis_id"):
        assert "OEIS ID  " + proposal["oeis_id"] in block

assert core.oeis_catalogue_issues() == []
first = core.OEIS_PROPOSALS[0]
cached = core._oeis_cached_families()[first["key"]]
original_terms = cached["terms"]
try:
    cached["terms"] = original_terms[:2]
    short_output = io.StringIO()
    with contextlib.redirect_stdout(short_output):
        core.print_oeis_proposals(first["key"])
    assert "SHORT: verified catalogue needs more terms" in short_output.getvalue()
finally:
    cached["terms"] = original_terms
assert core._oeis_data_terms(first, maxchars=1) == core._oeis_data_terms(
    first, maxchars=1, recompute=True
)
command = subprocess.run(
    [sys.executable, "-B", str(repo / "rfg_enum" / "core.py"), "proposals"],
    capture_output=True,
    text=True,
    timeout=10,
    check=True,
)
assert command.stdout == output.getvalue()
print("PASS cached display of all 37 full A-list records; "
      "no counting calls; %.3fs in-process" % elapsed)
