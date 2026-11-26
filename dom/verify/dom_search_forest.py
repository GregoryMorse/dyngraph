"""Native exploratory-forest retention for general rank repair.

The cache has O(n) original tokens and contains a positive residual
search's discovery arcs, not a checker-selected path or shortest-pair
table. Correctness uses the existing native FamilyQuery; original scans,
sparse scans, capture work and static compression are separate ledgers.
No general amortized positive-input bound is claimed.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter, deque
import copy
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_head_completion import HeadCompletion, add_row
from dom_residual_rank import FamilyQuery, ResidualRepair, verify_charge


class ForestRepair(ResidualRepair):
    def __init__(self, vertices, arcs, root, es_prefix=True):
        self.discovery = set()
        self.capture_mode, self.core_factor = 1, 6
        super().__init__(vertices, arcs, root, core=True, es_prefix=es_prefix)

    def target_star(self, v):
        tokens = super().target_star(v)
        for token in self.discovery:
            self.work["forest_cache_visits"] += 1
            if self.active[token]:
                tokens.add(token)
        assert len(self.discovery) <= 2*len(self.vertices)
        assert len(tokens) <= 6*len(self.vertices)
        return tokens

    def run_query(self, v, tokens=None):
        query = FamilyQuery(self, v, tokens)
        answer = query.run(capture=self.capture_mode if tokens is None else False)
        scope = "residual_core_" if tokens is not None else "residual_full_"
        for key, value in answer.work.items():
            self.work[scope+key] += value
        if tokens is None:
            self.work["residual_negative_input_visits" if answer.cut is not None
                      else "residual_positive_input_visits"] += answer.work["input_visits"]
            if answer.paths is not None:
                self.work["forest_replacements"] += 1
                self.work["forest_new_token_visits"] += len(answer.discovery)
                self.discovery = set(answer.discovery)
                assert all(self.active[t] for t in self.discovery)
                self.work["forest_peak_tokens"] = max(self.work["forest_peak_tokens"],
                                                      len(self.discovery))
                self.after_capture(answer, query)
        return answer

    def after_capture(self, answer, query):
        pass

    def delete(self, token):
        self.discovery.discard(token)
        super().delete(token)

    def assert_budgets(self):
        HeadCompletion.assert_budgets(self)
        n, m = len(self.vertices), len(self.arcs)
        assert self.work["residual_negative_input_visits"] <= m*n
        assert self.work["residual_star_group_visits"] <= m*n
        assert self.work["residual_star_dead_skips"] + self.work["fast_dead_token_skips"] <= m
        assert self.work["residual_union_input_slots"] <= 4*m*n
        for scope in ("residual_core_", "residual_full_"):
            assert self.work[scope+"context_vertices"] <= m*n
            assert self.work[scope+"context_descendants"] <= m*n
            assert self.work[scope+"state_pops"] <= 2*m*n
            assert self.work[scope+"first_unit_tree_steps"] <= m*n
            assert self.work[scope+"lift_tree_steps"] <= 2*m*n
            assert self.work[scope+"successor_formula_visits"] <= 3*m*n
        assert self.work["residual_core_core_token_builds"] <= self.core_factor*m*n
        assert self.work["residual_core_input_visits"] <= self.core_factor*m*n
        assert self.work["residual_full_search_forest_state_visits"] <= 2*m*n
        assert self.work["forest_cache_visits"] <= 2*m*n
        assert len(self.discovery) <= 2*n

    def report(self):
        return dict(super().report(), exploratory_cache=True,
                    full_positive_scan_budget_closed=False,
                    static_compression_bound_closed=False,
                    negative_update_fallback_native_bound_closed=False)


class BulkRepair(ForestRepair):
    """One original side-entry per head; no per-query or per-source matrix.

    Each build is a directed out-tree in the genuinely explored off-unit
    relation. Retained entries from different builds may form cycles;
    they are candidate original arcs, NOT assumed connectivity answers.
    The native residual query checks every returned repair pair.
    """
    def __init__(self, vertices, arcs, root, es_prefix=True):
        self.side_parent, self.winning = {}, set()
        self.last_capture_source = None
        self.last_capture_forbidden = ()
        super().__init__(vertices, arcs, root, es_prefix)
        self.capture_mode, self.core_factor = 2, 9

    def target_star(self, v):
        tokens = super().target_star(v)
        for token in self.side_parent.values():
            self.work["side_cache_visits"] += 1
            if self.active[token]:
                tokens.add(token)
        for token in self.winning:
            self.work["winning_cache_visits"] += 1
            if self.active[token]:
                tokens.add(token)
        assert len(tokens) <= 9*len(self.vertices)
        return tokens

    def after_capture(self, answer, query):
        self.winning = {t for path in answer.paths for t in path}
        self.work["winning_cache_writes"] += len(self.winning)
        assert len(self.winning) <= 2*len(self.vertices)
        roots = [self.arcs[path[0]][1] for path in answer.paths
                 if self.arcs[path[0]][1] not in query.on_path]
        if not roots:
            return  # A direct h-to-v rank certificate has no side region.
        root = min(roots)
        assert root in query.cells and any(self.arcs[path[0]] == (query.h, root)
                                           for path in answer.paths)
        source_token = next(path[0] for path in answer.paths
                            if self.arcs[path[0]] == (query.h, root))
        self.last_capture_source = (query.h, root, source_token)
        self.last_capture_forbidden = tuple(sorted(query.on_path))
        self.work["side_capture_forbidden_vertices"] += len(query.on_path)
        outgoing = {x: [] for x in query.cells}
        self.work["side_build_vertices"] += len(outgoing)
        for token in answer.offpath_arcs:
            self.work["side_relation_build_visits"] += 1
            u, x = self.arcs[token]
            top = query.anchor[u]
            assert top not in query.on_path and x not in query.on_path
            outgoing[top].append(token)
        queue, seen = deque([root]), {root}
        while queue:
            x = queue.popleft()
            self.work["side_tree_vertices"] += 1
            for token in outgoing[x]:
                self.work["side_relation_scan_visits"] += 1
                y = self.arcs[token][1]
                if y not in seen:
                    seen.add(y)
                    self.side_parent[y] = token
                    self.work["side_entry_writes"] += 1
                    queue.append(y)
        assert len(self.side_parent) <= len(self.vertices)
        self.work["side_peak_entries"] = max(self.work["side_peak_entries"],
                                              len(self.side_parent))

    def delete(self, token):
        self.last_capture_source = None
        self.last_capture_forbidden = ()
        head = self.arcs[token][1]
        if self.side_parent.get(head) == token:
            del self.side_parent[head]
        self.winning.discard(token)
        super().delete(token)

    def assert_budgets(self):
        super().assert_budgets()
        n, m = len(self.vertices), len(self.arcs)
        assert self.work["side_cache_visits"] <= m*n
        assert self.work["winning_cache_visits"] <= 2*m*n
        assert self.work["side_entry_writes"] <= m*n
        assert self.work["side_capture_forbidden_vertices"] <= m*n
        assert self.work["side_relation_build_visits"] <= self.work["residual_positive_input_visits"]
        assert self.work["side_relation_scan_visits"] <= self.work["residual_positive_input_visits"]

    def report(self):
        row = super().report()
        return dict(row, bulk_offpath_cache=True,
                    positive_discovery_record_visits=row.get("residual_positive_input_visits", 0)
                         +row.get("side_relation_build_visits", 0)
                         +row.get("side_relation_scan_visits", 0))


def audit_word(vertices, arcs, word, root=0, es_prefix=True, bulk=True):
    actor = (BulkRepair if bulk else ForestRepair)(vertices, arcs, root, es_prefix)
    ledger = set()
    actor.check()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor, ledger)
    return dict(actor.report(), checker_negative_fact_count=len(ledger))


def temporal(t, eras, bulk=True):
    q, z = 1, 2
    tails = tuple(range(3, t+3))
    heads = tuple(range(t+3, t+eras+3))
    vertices = tuple(range(t+eras+3))
    arcs = [(0, q), (0, z)] + [(0, v) for v in heads] + [(q, v) for v in heads]
    arcs += [(q, u) for u in tails]
    arcs += [(v, u) for u in tails for v in heads]
    arcs += [(u, other) for other in tails for u in tails if u != other]
    arcs += [(z, u) for u in tails]
    arcs += [(u, v) for v in heads for u in tails]
    actor = (BulkRepair if bulk else ForestRepair)(vertices, arcs, 0)
    actor.check()
    flat, word, era_full_queries = dict(actor.d), [], []
    for external in heads:
        full_before = actor.work["forest_replacements"]
        v = actor.index[external]
        direct = next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)
        assert direct in actor.certificate
        actor.delete(direct)
        actor.check()
        word.append(direct)
        while sum(actor.active[e] for e in actor.incoming[v]
                  if actor.names[actor.arcs[e][0]-1] in tails) > 1:
            options = [e for e in actor.certificate if actor.arcs[e][1] == v
                       and actor.names[actor.arcs[e][0]-1] in tails]
            assert len(options) == 1
            actor.delete(options[0])
            actor.check()
            word.append(options[0])
        assert actor.d == flat
        era_full_queries.append(actor.work["forest_replacements"] - full_before)
        if bulk:
            assert era_full_queries[-1] <= 1
    row = actor.report()
    assert len(word) == eras*t
    assert row["true_parent_changes"] == row["candidate_H_input_slots"] == 0
    if bulk:
        assert row["positive_discovery_record_visits"] <= 3*eras*len(arcs)
    return dict(row, t=t, eras=eras, word=word, actual_D_always_flat=True,
                era_full_queries=era_full_queries,
                positive_scan_ratio=row.get("residual_positive_input_visits", 0)/
                                    (len(arcs)*len(vertices)))


def protected_adversary(payload, seed):
    """Word selector ONLY: trial copies do not participate in live repair.

    Every chosen deletion strikes the actual current certificate, keeps
    all true parents fixed, and leaves the two original root sources
    untouched. The selector maximizes measured positive discovery cost.
    Its trial work and repeated-source census are not live state.
    """
    rng = random.Random(seed)
    ordinary = tuple(range(3, payload+3))
    vertices = tuple(range(payload+3))
    arcs = [(0, 1), (0, 2)] + [(1, v) for v in ordinary]
    pairs = set(arcs)
    for i, u in enumerate(ordinary):
        for v in (ordinary[(i+1) % payload], ordinary[(i-1) % payload]):
            if u != v and (u, v) not in pairs:
                arcs.append((u, v))
                pairs.add((u, v))
    for u in ordinary:
        for v in ordinary:
            if u != v and (u, v) not in pairs and rng.random() < .55:
                arcs.append((u, v))
                pairs.add((u, v))
    arcs.append((2, ordinary[0]))
    actor = BulkRepair(vertices, arcs, 0)
    actor.check()
    flat = dict(actor.d)
    assert all(p == actor.root for v, p in flat.items() if v != actor.root)
    word, source_counts, observations = [], Counter(), []
    source_target_counts, source_target_forbidden_counts = Counter(), Counter()
    trial_count = 0
    while True:
        best = None
        for token in sorted(actor.certificate - {0, 1}):
            trial = copy.deepcopy(actor)
            before = trial.report().get("positive_discovery_record_visits", 0)
            trial.delete(token)
            trial.check()
            trial_count += 1
            if trial.d != flat:
                continue
            gain = trial.report()["positive_discovery_record_visits"] - before
            score = gain, -token
            if best is None or score > best[0]:
                best = score, token
        if best is None:
            break
        token = best[1]
        before = actor.report().get("positive_discovery_record_visits", 0)
        assert token in actor.certificate
        actor.delete(token)
        actor.check()
        assert actor.d == flat and actor.active[0] and actor.active[1]
        gain = actor.report()["positive_discovery_record_visits"] - before
        assert gain == best[0][0], "same legal prefix must replay the selected native update"
        word.append(token)
        source = actor.last_capture_source
        if source is not None:
            source_counts[source] += 1
            target = actor.arcs[token][1]
            source_target_counts[source, target] += 1
            source_target_forbidden_counts[source, target, actor.last_capture_forbidden] += 1
            h, s, entry = source
            assert actor.active[entry] and actor.arcs[entry] == (h, s)
        observations.append(dict(token=token, discovery=gain, source=source,
                                 target=actor.arcs[token][1],
                                 forbidden=actor.last_capture_forbidden))
    row = actor.report()
    return dict(row, arcs=arcs, word=word, observations=observations,
                actual_D_always_flat=True, original_root_sources_unchanged=True,
                adversary_trial_count=trial_count,
                checker_capture_sources=[dict(source=k, count=v)
                                         for k, v in sorted(source_counts.items())],
                checker_max_same_source=max(source_counts.values(), default=0),
                checker_max_same_source_target=max(source_target_counts.values(), default=0),
                checker_max_same_source_target_forbidden=max(source_target_forbidden_counts.values(), default=0),
                positive_discovery_ratio=row.get("positive_discovery_record_visits", 0)/
                                         (len(arcs)*len(vertices)))


def focused_guards(bulk=True):
    seed = [(0, 1), (0, 2), (0, 4), (1, 3), (4, 3), (2, 3), (1, 4), (3, 4)]
    rows = {"upstream_root_zero": audit_word(tuple(range(5)), seed, [2], bulk=bulk)}
    # The same upstream obstruction below a permanent non-root source.
    shifted = [(0, 1)] + [(u+1, v+1) for u, v in seed]
    actor = (BulkRepair if bulk else ForestRepair)(tuple(range(6)), shifted, 0)
    actor.check()
    head = actor.index[5]
    assert actor.d[head] == actor.index[1] != actor.root
    actor.delete(3)
    actor.check()
    assert actor.d[head] == actor.index[1]
    rows["upstream_nonroot_source"] = actor.report()
    names = (0, "q", ("z", 1), 7, ("v", 2))
    mixed = [(names[u], names[v]) for u, v in seed]
    rows["mixed_identifiers"] = audit_word(names, mixed, [2], bulk=bulk)
    rows["isolated_self_loop"] = audit_word(tuple(range(3)), [(0, 1), (1, 1)],
                                            [0, 1], bulk=bulk)
    parallel = [(0, 1), (0, 1), (0, 2), (1, 3), (2, 3),
                (3, 1), (3, 3), (2, 0), (1, 2), (3, 2)]
    rows["parallel_self_root_in"] = audit_word(tuple(range(4)), parallel,
                                               [0, 1, 4, 6, 7, 2, 3, 8, 9, 5], bulk=bulk)
    nested = [(0, 1), (1, 2), (2, 3), (1, 4), (3, 4), (3, 5), (4, 5), (5, 4)]
    rows["negative_cut_not_new_parent"] = audit_word(tuple(range(6)), nested, [3], bulk=bulk)
    return rows


def regression(seed, words, exhaustive, bulk=True):
    rng, total = random.Random(seed), Counter()
    for _ in range(words):
        n = rng.randrange(3, 11)
        arcs = [(u, v) for u in range(n) for v in range(n)
                if u != v and rng.random() < .32]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        actor = (BulkRepair if bulk else ForestRepair)(tuple(range(n)), arcs, 0)
        actor.check()
        ledger = set()
        for token in word:
            actor.delete(token)
            actor.check()
            verify_charge(actor, ledger)
        add_row(total, actor.report())
    result = dict(seed=seed, random_words=words, bulk=bulk, random=dict(total),
                  general_bound_closed=False,
                  temporal=[temporal(t, t, bulk) for t in (2, 3, 4, 6, 8, 12, 16)])
    result["focused_guards"] = focused_guards(bulk)
    result["temporal_asymmetric"] = [temporal(4, 9, bulk), temporal(9, 4, bulk)]
    if bulk:
        result["protected_adversary"] = [protected_adversary(p, seed+p)
                                          for p in (4, 6, 8, 10)]
    if exhaustive:
        possibilities = [(u, v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        for mask in range(1 << len(possibilities)):
            arcs = [e for i, e in enumerate(possibilities) if mask >> i & 1]
            for token in range(len(arcs)):
                add_row(total, audit_word(tuple(range(4)), arcs, [token], bulk=bulk))
        result["exhaustive_four"] = dict(total)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261009)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--predecessor-only", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_search_forest_results.json")
    args = parser.parse_args()
    result = regression(args.seed, args.random_words, args.exhaustive_four,
                        bulk=not args.predecessor_only)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    print(json.dumps(dict(status="PASS", random=result["random"],
                          temporal=[{k: row.get(k, 0) for k in
                                     ("t", "forest_replacements", "residual_core_positive_queries",
                                      "residual_positive_input_visits", "positive_scan_ratio")}
                                    for row in result["temporal"]]), indent=2))


if __name__ == "__main__":
    main()
