"""Reproducible controls for the authorized full/reduced return-key errata.

Literal small graphs, not catalogue terms, supply the keyed-table oracle.
Stored sequence data is comparison-only. Run under the project memory guard.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import hashlib
import importlib
import json
from pathlib import Path
import sys
import time
import zipfile


REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum import core


def strong(rows):
    n = len(rows)
    if not n:
        return False
    for start in range(n):
        reached = frontier = 1 << start
        while frontier:
            targets = 0
            while frontier:
                bit = frontier & -frontier
                targets |= rows[bit.bit_length() - 1]
                frontier ^= bit
            frontier = targets & ~reached
            reached |= frontier
        if reached != (1 << n) - 1:
            return False
    return True


def literal_G(k, marks, children, has_return):
    n = k + 1
    old_n = n - has_return
    if marks + children > old_n - 1:
        return {}
    child_labels = range(old_n - children, old_n)
    required = tuple(range(1, marks + 1)) + tuple(child_labels)
    out = Counter()
    for rows in core._sc_flat(n):
        if has_return:
            if rows[-1] != 1:
                continue
            old_mask = (1 << old_n) - 1
            if not strong([row & old_mask for row in rows[:-1]]):
                continue
        mask = core._sc_mask(rows, n)
        if not all(core._mask_reducible(mask, n, v) for v in required):
            continue
        return_bit = 1 << (n - 1) if has_return else 0
        word = tuple(sorted((rows[v].bit_count(), int(bool(rows[v] & return_bit)))
                            for v in child_labels))
        key = (rows[0].bit_count(), int(bool(rows[0] & return_bit)), word,
               sum(bool(row & return_bit) for row in rows))
        out[key] += 1
    return dict(out)


def check_keyed_tables():
    configs = keys = named_configs = named_keys = 0
    for k in range(4):
        for has_return in (0, 1):
            for marks in range(k + 1):
                for children in range(k + 1 - marks):
                    if marks + children + has_return > k:
                        continue
                    expected = literal_G(k, marks, children, has_return)
                    actual = core._ff_levelG_full(k, marks, children, has_return)
                    assert actual == expected, (k, marks, children, has_return,
                                                actual, expected)
                    reduced = {}
                    for (d, rd, word, fullQ), weight in actual.items():
                        tgs = tuple(sorted((T - g, g) for T, g in word))
                        qbar = fullQ - rd - sum(g for _T, g in word)
                        assert qbar >= 0
                        reduced[(d, rd, tgs, qbar)] = weight
                    assert reduced == core._ff_levelG(k, marks, children, has_return)
                    configs += 1
                    keys += len(actual)
    # Independent old-graph-plus-return enumeration, with named children.
    for m in range(1, 5):
        root, return_tables = core._tt_brute_tables(m)
        for (size, children, marks), expected in root.items():
            assert core._ff_R_table(size, children, marks) == expected
        for (size, children, marks), expected in return_tables.items():
            assert core._ff_M_table(size, children, marks) == expected
            full_expected = {
                (qH + sum(g for _t, g in word),
                 tuple((t + g, g) for t, g in word)): weight
                for (qH, word), weight in expected.items()
            }
            assert core._ff_M_full_table(size, children, marks) == full_expected
            named_configs += 1
            named_keys += len(expected)
    # The formal three-vertex witness: old h<->c, c->r, r->h.
    witness = [2, 1 | 4, 1]
    key = (1, 0, (), 1)
    assert strong(witness)
    assert core._mask_reducible(core._sc_mask(witness, 3), 3, 1)
    assert key in core._ff_levelG_full(2, 1, 0, 1)
    assert (1, 1, (), 0) in core._ff_levelG(1, 0, 0, 1)
    assert (1, 1, (), 1) in core._ff_levelG_full(1, 0, 0, 1)
    # The incorrect full-q + entry-shot expression would give 2, not 1.
    assert 1 + 1 != key[-1]
    return {"G_configurations": configs, "G_keys": keys,
            "named_return_configurations": named_configs,
            "named_return_keys": named_keys,
            "three_vertex_witness": "pass"}


class RemoveDocstrings(ast.NodeTransformer):
    def visit_FunctionDef(self, node):
        self.generic_visit(node)
        if node.body and isinstance(node.body[0], ast.Expr):
            value = node.body[0].value
            if isinstance(value, ast.Constant) and isinstance(value.value, str):
                node.body = node.body[1:]
        return node


def bodies(path):
    tree = RemoveDocstrings().visit(ast.parse(path.read_text(encoding="utf-8-sig")))
    return {node.name: ast.dump(node, include_attributes=False)
            for node in tree.body if isinstance(node, ast.FunctionDef)}


def check_unchanged_algorithms(backup):
    report = {}
    files = ("core.py", "unlabeled_reducible_cfgs.py", "everywhere_reducible.py",
             "valid_header_elections.py", "unlabeled_reducible_elections.py")
    for name in files:
        old = bodies(backup / "rfg_enum" / name)
        new = bodies(REPO / "rfg_enum" / name)
        changed = [fn for fn, body in old.items() if new.get(fn) != body]
        assert not changed, (name, changed)
        added = set(new) - set(old)
        allowed = {"_ff_levelG_full", "_ff_M_full_table"} if name == "core.py" else set()
        assert added == allowed, (name, added)
        report[name] = {"unchanged_existing_function_bodies": len(old),
                        "new_lossless_adapters": sorted(added)}
    return report


def check_sequences():
    known = json.loads((REPO / "rfg_enum" / "sequence_data.json").read_text())
    families = known["families"]
    modules = {name: importlib.import_module("rfg_enum." + name) for name in (
        "everywhere_reducible", "valid_header_elections", "unlabeled_reducible_elections")}
    groups = {
        "everywhere_reducible": ("everywhere_reducible_sequence", (
            "labeled_strong_all_valid_headers", "sese_all_valid_blocks", "flat_plus_one_return",
            "flat_everywhere_reducible", "labeled_flat_strong")),
        "valid_header_elections": ("valid_header_sequence", (
            "labeled_reducible_digraphs_some", "labeled_reducible_digraphs_every",
            "labeled_strong_some_valid_header", "labeled_strong_no_valid_header",
            "labeled_strong_two_valid_headers", "labeled_reducible_selfcores")),
        "unlabeled_reducible_elections": ("unlabeled_election_sequence", (
            "unlabeled_reducible_digraphs_some", "unlabeled_reducible_digraphs_every",
            "unlabeled_reducible_digraphs_some_loops", "unlabeled_reducible_digraphs_every_loops",
            "unlabeled_strong_all_valid", "unlabeled_strong_uee")),
    }
    results = {}
    for module, (fn, names) in groups.items():
        for name in names:
            nmax = 5 if name == "labeled_reducible_selfcores" else 8
            if name == "flat_plus_one_return":
                nmax = 19
            record = families[name]
            actual = list(getattr(modules[module], fn)(name, nmax))
            count = nmax - record["offset"] + 1
            assert actual == record["terms"][:count], (name, actual, record["terms"][:count])
            results[name] = {"offset": record["offset"], "through_n": nmax,
                             "terms_matched": len(actual)}
            print("PASS sequence", name, "through", nmax, flush=True)
    proposal = next(p for p in core.OEIS_PROPOSALS if p["key"] == "flat_plus_one_return")
    assert proposal["offset"] == 0
    assert core.flat_return_closed(0) == [1]
    # A contains only the isolated return r; adding h gives h <-> r.
    # The unique incoming return arc is in D, not in its acyclic part A.
    assert strong([2, 1])
    assert all(core._mask_reducible(core._sc_mask([2, 1], 2), 2, v)
               for v in range(2))
    assert strong([0])
    results["A400124_zero_atom_control"] = {
        "local_offset": 0, "a(0)": 1,
        "return_indegree_in_A": 0, "return_indegree_in_D": 1}
    return results


def check_manuscript_archive():
    expected = {
        "reducibleflowgraphenumeration.tex", "peel_theorem.tex",
        "equivariant_elections.tex", "inverse_t2_recurrence.tex",
        "two_root_recurrence.tex", "header_statistics.tex",
        "validation_ledger.tex", "appendix_algorithms.tex",
        "appendix_moments.tex", "biblio.bib", "reducibleflowgraphenumeration.bbl"}
    paper = REPO / "enum_paper"
    with zipfile.ZipFile(paper / "reducibleflowgraphenumeration_arxiv.zip") as archive:
        assert set(archive.namelist()) == expected
        assert len(archive.namelist()) == len(expected)
        for name in expected:
            assert archive.read(name) == (paper / name).read_bytes(), name
    return {"files": len(expected), "all_bytes_match_current_sources": True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backup", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    started = time.perf_counter()
    result = {"scope": "Small literal graph controls and unchanged evaluator regression; not a full Lean closure claim."}
    result["keyed_tables"] = check_keyed_tables()
    print("PASS literal keyed tables", result["keyed_tables"], flush=True)
    result["algorithm_bodies"] = check_unchanged_algorithms(args.backup)
    old_data = json.loads((args.backup / "rfg_enum" / "sequence_data.json").read_text())
    new_data = json.loads((REPO / "rfg_enum" / "sequence_data.json").read_text())
    assert {key: (row["offset"], row["terms"]) for key, row in old_data["families"].items()} == {
        key: (row["offset"], row["terms"]) for key, row in new_data["families"].items()}
    result["all_catalogue_terms_and_offsets_unchanged"] = True
    old_inventory = json.loads((args.backup / "enum_paper" / "formal" / "STATEMENT_INVENTORY.json").read_text())
    sys.path.insert(0, str(REPO / "enum_paper" / "formal"))
    from inventory import inventory
    now_inventory = inventory()
    assert {row["id"]: row["statement_sha256"] for row in old_inventory} == {
        row["id"]: row["statement_sha256"] for row in now_inventory}
    result["all_original_theorem_statement_hashes_unchanged"] = len(now_inventory)
    result["sequence_regressions"] = check_sequences()
    result["manuscript_source_archive"] = check_manuscript_archive()
    result["seconds"] = round(time.perf_counter() - started, 3)
    result["result"] = "pass"
    result["source_sha256"] = {
        name: hashlib.sha256((REPO / name).read_bytes()).hexdigest()
        for name in ("enum_paper/appendix_algorithms.tex", "enum_paper/header_statistics.tex",
                     "rfg_enum/core.py", "rfg_enum/everywhere_reducible.py",
                     "rfg_enum/valid_header_elections.py", "rfg_enum/unlabeled_reducible_elections.py")}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print("PASS all return-key errata controls in", result["seconds"], "seconds", flush=True)


if __name__ == "__main__":
    main()
