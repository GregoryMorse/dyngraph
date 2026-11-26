"""Proof-map inventory and first experiments for the dominator research reset.

This is a reference/research program, not a decremental time-bound claim.
Reference-solve calls and adjacency entries visited by the failure searches
are counted. LT's internal work, adjacency construction, and the tiny path
enumerator are checker work outside this traversal counter, not hidden
operations of a claimed update algorithm. It does not write lnf/formal.
Run from any directory; all paths are resolved relative to this file.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import itertools
import json
import math
from pathlib import Path
import random
import re
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))


@dataclass
class Work:
    static_solves: int = 0
    reachability_calls: int = 0
    adjacency_entries_visited: int = 0
    lt_checker_calls: int = 0


def adjacency(vertices, arcs):
    out = {v: [] for v in vertices}
    for u, v in arcs:
        out[u].append(v)
    return out


def reachable(out, root, excluded=None, work=None):
    if root == excluded:
        return set()
    if work is not None:
        work.reachability_calls += 1
    seen, stack = {root}, [root]
    while stack:
        u = stack.pop()
        for v in out[u]:
            if work is not None:
                work.adjacency_entries_visited += 1
            if v != excluded and v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def exact_dominators(vertices, arcs, root, work):
    """Small-graph reference via independent single-vertex-failure searches."""
    work.static_solves += 1
    out = adjacency(vertices, arcs)
    live = reachable(out, root, work=work)
    rows = {x: reachable(out, root, x, work) for x in live if x != root}
    dom = {v: {root, v} | {x for x in rows if v not in rows[x]}
           for v in live}
    parents = {root: None}
    for v in live - {root}:
        proper = dom[v] - {v}
        parents[v] = max(proper, key=lambda x: len(dom[x]))
        # This checks the chain property rather than resolving ties by fiat.
        assert all(x == parents[v] or x in dom[parents[v]] for x in proper)
    return parents, dom, rows


def independent_lt(vertices, arcs, root):
    # The existing LT implementation uses integer 0 as a sentinel.  Fixtures
    # intentionally use vertex IDs 1..n and root 1.
    from dominators import tarjan_doms
    tree = tarjan_doms(root, adjacency(vertices, arcs), use_ds=False)
    return dict(tree.pred)


def validate_root_projection(vertices, arcs, root, work):
    parents, dom, rows = exact_dominators(vertices, arcs, root, work)
    work.lt_checker_calls += 1
    assert parents == independent_lt(vertices, arcs, root)
    forward = adjacency(vertices, arcs + [(v, root) for v in vertices
                                         if v != root])
    backward = adjacency(vertices, [(v, u) for u, v in arcs]
                         + [(root, v) for v in vertices if v != root])
    ordinary = set(parents)
    for x, row in rows.items():
        root_scc = (reachable(forward, root, x, work)
                    & reachable(backward, root, x, work))
        assert root_scc == row
        assert ordinary - row == {v for v in ordinary if x in dom[v]}
        for u, v in arcs:
            predicted = (u in ordinary and v in ordinary
                         and x not in dom[u] and x not in dom[v])
            assert predicted == (u in row and v in row)
    return parents, dom, rows


def deletion_word(vertices, arcs, word, root=1):
    work = Work()
    parents, dom, rows = validate_root_projection(vertices, arcs, root, work)
    gained = set()
    changes = 0
    peak_matrix_entries = sum(len(row) for row in rows.values())
    current = list(arcs)
    for dead in word:
        current.remove(dead)
        new_parents, new_dom, new_rows = validate_root_projection(
            vertices, current, root, work)
        for x in rows.keys() & new_rows.keys():
            assert new_rows[x] <= rows[x]
        for v in new_dom:
            assert dom[v] <= new_dom[v]
            for x in new_dom[v] - dom[v]:
                assert (x, v) not in gained
                gained.add((x, v))
        changes += sum(parents[v] != new_parents[v]
                       for v in new_parents if v in parents)
        parents, dom, rows = new_parents, new_dom, new_rows
        peak_matrix_entries = max(peak_matrix_entries,
                                  sum(len(row) for row in rows.values()))
    assert len(gained) <= len(vertices) ** 2
    return dict(n=len(vertices), m=len(arcs), deletions=len(word),
                new_dominance_pairs=len(gained), parent_changes=changes,
                peak_explicit_failure_memberships=peak_matrix_entries,
                compressed_tree_vertices=len(vertices), **vars(work))


def all_paths(out, source, sink):
    paths = []
    stack = [(source, (source,))]
    while stack:
        u, path = stack.pop()
        if u == sink:
            paths.append(path)
            continue
        for v in out[u]:
            if v not in path:
                stack.append((v, path + (v,)))
    return paths


def pair_length(vertices, arcs, root, sink):
    paths = all_paths(adjacency(vertices, arcs), root, sink)
    return min((len(a) + len(b) - 2 for a, b in itertools.combinations(paths, 2)
                if set(a[1:-1]).isdisjoint(b[1:-1])), default=None)


def optimum_churn_fixture():
    vertices = tuple(range(1, 8))
    certificate = [(1, 2), (2, 4), (1, 5), (5, 6), (6, 7), (7, 4),
                   (2, 3), (5, 3), (3, 4)]
    arcs = certificate + [(1, 3)]
    work = Work()
    parent_g = exact_dominators(vertices, arcs, 1, work)[0]
    parent_h = exact_dominators(vertices, certificate, 1, work)[0]
    assert parent_g == parent_h
    old = pair_length(vertices, arcs, 1, 4)
    new = pair_length(vertices, certificate, 1, 4)
    assert (old, new) == (4, 5)
    return dict(n=7, m=10, deleted=[1, 3],
                shortest_pair_before=old, shortest_pair_after=new,
                certificate_arc_changes=0, dominator_changes=0,
                conclusion="exact shortest-pair maintenance is a stronger task",
                **vars(work))


def multiple_failure_context_fixture():
    """The current D tree cannot encode a joint decomposition's contexts."""
    vertices = (1, 2, 3, 4)
    diamond = [(1, 2), (1, 3), (2, 4), (3, 4)]
    augmented = diamond + [(1, 4)]
    work = Work()
    pg, _, rg = exact_dominators(vertices, diamond, 1, work)
    ph, _, rh = exact_dominators(vertices, augmented, 1, work)
    assert pg == ph and rg == rh
    # Removing both intermediates differs despite identical single-failure
    # answers. A shared algorithm still has the original adjacency; this is
    # not an impossibility result for such an algorithm.
    pair_g = reachable(adjacency(vertices, []), 1, work=work)
    pair_h = reachable(adjacency(vertices, [(1, 4)]), 1, work=work)
    assert pair_g == {1} and pair_h == {1, 4}
    return dict(n=4, same_dominator_tree=True,
                same_single_failure_answers=True,
                removed_vertices=[2, 3],
                reach_without_pair_g=sorted(pair_g),
                reach_without_pair_h=sorted(pair_h),
                conclusion="multi-failure context membership needs more than D",
                **vars(work))


def sparse_reference(vertices, arcs, root, work):
    """Costly reverse-delete oracle, used solely to test certificate policies."""
    target = exact_dominators(vertices, arcs, root, work)[0]
    kept = list(arcs)
    for e in sorted(arcs):
        trial = [a for a in kept if a != e]
        if exact_dominators(vertices, trial, root, work)[0] == target:
            kept = trial
    return kept, target


def certificate_restart_attack(n):
    vertices = tuple(range(1, n + 1))
    arcs = list(itertools.permutations(vertices, 2))
    initial_m = len(arcs)
    work = Work()
    cert, parents = sparse_reference(vertices, arcs, 1, work)
    peak = len(cert)
    hits = 0
    word = []
    while True:
        # This is an adaptive, deterministic adversary.  It cannot refute
        # expected bounds against an oblivious randomized deletion word.
        chosen = None
        for e in sorted(cert):
            trial = [a for a in arcs if a != e]
            if exact_dominators(vertices, trial, 1, work)[0] == parents:
                chosen = e
                break
        if chosen is None:
            break
        arcs.remove(chosen)
        word.append(chosen)
        cert, got = sparse_reference(vertices, arcs, 1, work)
        assert got == parents
        peak = max(peak, len(cert))
        hits += 1
    return dict(n=n, m=initial_m, benign_certificate_hits=hits,
                peak_certificate_arcs=peak, actual_dominator_changes=0,
                deletion_word=word,
                adversary="adaptive deterministic", **vars(work))


def smaller_half_counterexample(tokens):
    sys.path.insert(0, str(ROOT / "scratchpad"))
    from r287_base_class_owner_dag_audit import BaseClassOwnerDag
    hook = BaseClassOwnerDag()
    occurrences = [("h", "b", i) for i in range(tokens)]
    signatures = [("sig", 0)] * tokens
    hook._refine([(o, s, 0) for o, s in zip(occurrences, signatures)])
    for step in range(1, tokens):
        for i in range(step, tokens):
            signatures[i] = ("sig", step)
        hook._refine([(o, s, 0) for o, s in zip(occurrences, signatures)])
    expected = tokens * (tokens - 1) // 2
    assert hook.moved_occurrences == expected
    return dict(tokens=tokens, splits=hook.class_splits,
                measured_moves=hook.moved_occurrences,
                true_small_half_upper_bound=tokens * math.ceil(math.log2(tokens)),
                scope="abstract publication fixture; no graph realizability claim",
                conclusion="current retention rule does not implement smaller-half")


def inventory():
    path = ROOT / "dom_paper" / "dynamicdominators.tex"
    raw = path.read_bytes()
    text = raw.decode("utf-8-sig")
    environments = []
    pattern = re.compile(r"\\begin\{(theorem|lemma|proposition|corollary|conjecture)\}"
                         r"(?:\[([^\]]*)\])?(.*?)\\end\{\1\}", re.S)
    for match in pattern.finditer(text):
        body = match.group(3)
        environments.append(dict(
            kind=match.group(1), title=" ".join((match.group(2) or "").split()),
            labels=re.findall(r"\\label\{([^}]+)\}", body),
            line=text.count("\n", 0, match.start()) + 1,
            references=sorted(set(re.findall(r"\\(?:ref|eqref)\{([^}]+)\}", body))),
            historical_round_mentions=len(re.findall(r"[Rr]ound[s]?\s+\d+", body)),
            correction_markers=len(re.findall(r"RETRACT|retract|correction|conditional", body)),
            characters=len(body)))
    log_path = ROOT / "dom" / "RESEARCH_LOG_dom.md"
    log = log_path.read_text(encoding="utf-8-sig")
    return dict(
        scope="syntactic inventory; statuses require mathematical review",
        source=str(path.relative_to(ROOT)).replace("\\", "/"),
        source_sha256=hashlib.sha256(raw).hexdigest(), source_bytes=len(raw),
        source_lines=len(text.splitlines()), research_log_bytes=log_path.stat().st_size,
        research_log_round_headings=len(re.findall(r"^##.*\bRound\b", log, re.M)),
        counts=dict(Counter(e["kind"] for e in environments)),
        environments_with_history=sum(bool(e["historical_round_mentions"])
                                      for e in environments),
        environments=environments)


def experiments(random_words, exhaustive_four):
    rows = [deletion_word(tuple(range(1, 5)),
                          [(1, 2), (1, 3), (2, 4), (3, 4), (4, 2)],
                          [(1, 2), (3, 4), (1, 3)])]
    rng = random.Random(20261003)
    for _ in range(random_words):
        n = rng.randint(4, 9)
        vertices = tuple(range(1, n + 1))
        arcs = [e for e in itertools.permutations(vertices, 2)
                if rng.random() < .4]
        word = list(arcs)
        rng.shuffle(word)
        rows.append(deletion_word(vertices, arcs, word))
    exhaustive = 0
    exhaustive_work = Counter()
    if exhaustive_four:
        vertices = (1, 2, 3, 4)
        possible = list(itertools.permutations(vertices, 2))
        for mask in range(1 << len(possible)):
            arcs = [e for i, e in enumerate(possible) if mask >> i & 1]
            # Check every one-deletion transition independently.
            for e in arcs:
                row = deletion_word(vertices, arcs, [e])
                for field in vars(Work()):
                    exhaustive_work[field] += row[field]
                exhaustive += 1
    random_work = {field: sum(row[field] for row in rows)
                   for field in vars(Work())}
    return dict(
        mode="reference diagnostics; no update-time theorem",
        instrumentation_scope=("reference solve/checker calls and failure-search "
                               "adjacency visits, including added return arcs; "
                               "not a complete operation-time ledger"),
        seed=20261003, random_words=random_words,
        tested_deletions=sum(row["deletions"] for row in rows),
        exhaustive_four_transitions=exhaustive,
        root_projection_violations=0, monotonicity_violations=0,
        virtual_arc_membership_violations=0,
        reference_work=random_work,
        exhaustive_reference_work=dict(exhaustive_work),
        optimum_churn=optimum_churn_fixture(),
        multiple_failure_context=multiple_failure_context_fixture(),
        smaller_half=[smaller_half_counterexample(n) for n in (32, 64, 128)],
        certificate_restarts=[certificate_restart_attack(n) for n in (4, 6, 8)],
        words=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true")
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.random_words < 0:
        parser.error("--random-words must be nonnegative")
    result = inventory() if args.inventory else experiments(
        args.random_words, args.exhaustive_four)
    serialized = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(serialized, encoding="utf-8")
    # Keep the console readable; the complete evidence lives in JSON.
    summary = {k: v for k, v in result.items()
               if k not in ("environments", "words")}
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
