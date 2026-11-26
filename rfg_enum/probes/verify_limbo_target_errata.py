"""Literal controls for the approved current-portal manuscript erratum.

Run under the project memory guard. Finite controls are not full proof closure.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
from itertools import product
import json
from math import factorial, prod
from pathlib import Path
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum import core, valid_header_elections as public


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def function_bodies(path):
    tree = ast.parse(path.read_text(encoding="utf-8-sig"))
    return {node.name: ast.dump(node, include_attributes=False)
            for node in tree.body if isinstance(node, ast.FunctionDef)}


def acyclic(rows):
    remaining = (1 << len(rows)) - 1
    while remaining:
        sinks = sum(1 << i for i, row in enumerate(rows)
                    if remaining & (1 << i) and not row & remaining)
        if not sinks:
            return False
        remaining ^= sinks
    return True


def dags(n):
    edges = [(i, j) for i in range(n) for j in range(n) if i != j]
    for mask in range(1 << len(edges)):
        rows = [0] * n
        for bit, (i, j) in enumerate(edges):
            if mask & (1 << bit):
                rows[i] |= 1 << j
        if acyclic(rows):
            yield rows


def literal_limbo(gamma, pool):
    total = 0
    for rows in dags(gamma):
        sources = sum(1 << i for i in range(gamma)
                      if all(not row & (1 << i) for row in rows))
        sinks = sum(1 << i for i, row in enumerate(rows) if not row)
        for portal_shots in range(1 << gamma):
            if portal_shots & sinks != sinks:
                continue
            # Bits are actual pool-to-limbo arcs. Every source needs a hit.
            for pool_shots in range(1 << (pool * gamma)):
                if all(not sources & (1 << i) or
                       any(pool_shots & (1 << (j * gamma + i))
                           for j in range(pool)) for i in range(gamma)):
                    total += 1
    return total


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for first in range(1, n - k + 2):
            for rest in compositions(n - first, k - 1):
                yield (first, *rest)


def election_formula(n, mode, dag_tables):
    total = Fraction(0)
    for k in range(1, n + 1):
        for sizes in compositions(n, k):
            labels = factorial(n) // prod(factorial(m) for m in sizes)
            subtotal = 0
            for rows in dag_tables[k]:
                weight = 1
                for j, m in enumerate(sizes):
                    if any(row & (1 << j) for row in rows):
                        weight *= m * core._reducible_labeled_system(m)[2][m - 1]
                    else:
                        weight *= core.count_labeled_strong_valid_headers(m, mode)
                for i, row in enumerate(rows):
                    weight *= ((1 << sizes[i]) - 1) ** row.bit_count()
                subtotal += weight
            total += Fraction(labels * subtotal, factorial(k))
    assert total.denominator == 1
    return int(total)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backup", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    started = time.perf_counter()
    result = {"scope": "Approved manuscript erratum, literal small graph controls, and unchanged counting code. Not a full Lean PROGRAM certificate."}
    before = args.backup
    for name in ("valid_header_elections.py", "everywhere_reducible.py",
                 "unlabeled_reducible_elections.py"):
        path = Path("rfg_enum") / name
        assert (REPO / path).read_bytes() == (before / path).read_bytes(), name
    assert function_bodies(REPO / "rfg_enum/core.py") == function_bodies(before / "rfg_enum/core.py")
    assert (REPO / "rfg_enum/sequence_data.json").read_bytes() == (before / "rfg_enum/sequence_data.json").read_bytes()
    result["standalone_sources_counting_function_ASTs_and_all_stored_terms_unchanged"] = True
    # Physical witness: h=0, current=1, limbo=2, next=0.
    rows = [6, 1, 2]
    assert rows in list(core._sc_flat(3))
    assert core._mask_reducible(core._sc_mask(rows, 3), 3, 1)
    assert rows[2] & 2 and not rows[2] & 1
    result["three_vertex_current_not_next_portal_witness"] = "pass"
    controls = []
    for gamma, pool in product(range(4), repeat=2):
        expected = literal_limbo(gamma, pool)
        assert public._fmm_yfac(gamma, pool) == core._fmm_yfac(gamma, pool) == expected
        controls.append({"gamma": gamma, "pool": pool, "count": expected})
    result["literal_limbo_controls"] = controls
    flat = []
    for n in range(2, 6):
        expected = sum(core._mask_reducible(core._sc_mask(rows, n), n, 1)
                       for rows in core._sc_flat(n))
        assert expected == public.count_labeled_flat_marked(n) == core.count_labeled_flat_marked(n)
        flat.append({"n": n, "count": expected})
    result["literal_flat_marked_graph_controls"] = flat
    data = json.loads((REPO / "rfg_enum/sequence_data.json").read_text())
    family = core._PROGRAM_FAMILY_SPECS["valid_header_elections"]
    prefixes = {}
    for key in family["calls"]:
        nmax = 5 if key == "labeled_reducible_selfcores" else 8
        actual = list(public.valid_header_sequence(key, nmax))
        row = data["families"][key]
        assert actual == row["terms"][:nmax - row["offset"] + 1], key
        proposal = next(p for p in core.OEIS_PROPOSALS if p["key"] == key)
        assert proposal.get("oeis_id") is None
        prefixes[key] = {"offset": row["offset"], "through_n": nmax, "matched_terms": len(actual)}
    result["six_valid_header_prefix_regressions"] = prefixes
    tables = {k: list(dags(k)) for k in range(1, 5)}
    elections = []
    for n, mode in product(range(1, 5), ("some", "every")):
        actual = election_formula(n, mode, tables)
        assert actual == public.count_labeled_election_exact(n, mode)
        elections.append({"n": n, "mode": mode, "count": actual})
    result["explicit_weighted_DAG_election_formula_controls"] = elections
    issues = core.oeis_catalogue_issues()
    assert not issues, issues
    result["oeis_catalogue_audit"] = "pass"
    result["source_sha256"] = {str(path).replace("\\", "/"): digest(REPO / path)
        for path in (Path("rfg_enum/core.py"), Path("rfg_enum/valid_header_elections.py"),
                     Path("rfg_enum/sequence_data.json"))}
    result["seconds"] = round(time.perf_counter() - started, 3)
    result["result"] = "pass"
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
