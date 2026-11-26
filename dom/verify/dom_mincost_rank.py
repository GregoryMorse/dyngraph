"""Native source-reduced minimum rank-pair repair, with frozen head bounds.

Original arcs have capacity two: a direct parent arc may serve both paths.
This is not the distinct-last-arc flame oracle. Global minimum is certified
only by a physical pair at an admissible head bound, or a full native
Dijkstra query. Independent Bellman--Ford flow solves are CHECKER-ONLY.
No general amortized positive-input or complete dominator bound is claimed.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import heapq
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_residual_rank import Answer, FamilyQuery, verify_charge
from dom_search_forest import BulkRepair
from dom_head_completion import add_row


class MinimumQuery(FamilyQuery):
    def run(self, capture=False):
        a, h, v = self.actor, self.h, self.v
        source, sink = (h, 1), (v, 0)
        parent, distance = {sink: None}, {sink: 0}
        queue, settled, scanned, offpath_arcs = [(0, 0, sink)], set(), [], []
        serial, found = 0, False

        def offer(x, toward, step, value):
            nonlocal serial
            if x not in settled and value < distance.get(x, float("inf")):
                distance[x] = value
                parent[x] = (toward, step)
                serial += 1
                heapq.heappush(queue, (value, -serial, x))
                self.work["minimum_heap_pushes"] += 1
                self.work["minimum_heap_peak"] = max(self.work["minimum_heap_peak"], len(queue))
            return x == source

        while queue and not found:
            value, _, state = heapq.heappop(queue)
            self.work["minimum_heap_pops"] += 1
            if state in settled or value != distance[state]:
                self.work["minimum_heap_stales"] += 1
                continue
            settled.add(state)
            self.work["state_pops"] += 1
            x, side = state
            if side == 0:
                assert x != h
                scanned.append(x)
                for token in self.incoming[x]:
                    self.work["input_visits"] += 1
                    if not a.active[token]:
                        continue
                    u, _ = a.arcs[token]
                    top = self.anchor.get(u)
                    if top is None or top == x or top == v:
                        continue
                    reduced = 1+a.es.level[u]-a.es.level[x]
                    assert reduced >= 0
                    self.work["minimum_reduced_cost_reads"] += 1
                    if capture == 2 and x not in self.on_path and top not in self.on_path:
                        offpath_arcs.append(token)
                        self.work["offpath_relation_captures"] += 1
                    if offer((top, 1), state, ("arc", token, 1), value+reduced):
                        # A valid direct source arc has reduced cost zero.
                        # Its predecessor was minimum-settled, so discovery
                        # already certifies the final source distance.
                        assert u == h and reduced == 0
                        assert distance[source] == value
                        found = True
                        break
                if not found and x in self.on_path and x not in (h, v):
                    offer((x, 1), state, ("copy", x, -1), value)
            else:
                assert x not in (h, v)
                if x not in self.on_path:
                    offer((x, 0), state, ("copy", x, 1), value)
                if x in self.next_unit:
                    following, token = self.next_unit[x]
                    offer((following, 0), state, ("arc", token, -1), value)
        assert len(settled) <= 2*len(self.cells)
        assert self.work["minimum_heap_peak"] <= self.work["input_visits"]+3*len(self.cells)
        if not found:
            cuts = [x for x in self.on_path if x not in (h, v)
                    and (x, 1) in distance and (x, 0) not in distance]
            assert len(cuts) == 1 and cuts[0] not in scanned
            self.work["negative_queries"] += 1
            answer = Answer(None, cuts[0], tuple(scanned), self.work)
            answer.minimum_pair_value = None
            return answer
        source_value, _, source_state = heapq.heappop(queue)
        assert source_state == source and source_value == distance[source]
        self.work["minimum_heap_pops"] += 1
        self.work["minimum_source_extractions"] += 1
        self.work["state_pops"] += 1
        answer = self.finish(parent, scanned, capture, offpath_arcs)
        answer.minimum_pair_value = sum(len(path) for path in answer.paths)
        assert answer.minimum_pair_value == 2*(a.es.level[v]-a.es.level[h])+distance[source]
        self.work["minimum_final_reduced_distance"] += distance[source]
        return answer


class MinimumRepair(BulkRepair):
    def __init__(self, vertices, arcs, root):
        self.minimum_bounds, self.checker_queries = {}, []
        self.last_minimum_answer = None
        super().__init__(vertices, arcs, root, es_prefix=False)

    def delete(self, token):
        self.checker_queries.clear()
        self.last_minimum_answer = None
        super().delete(token)

    def run_query(self, v, tokens=None):
        query = MinimumQuery(self, v, tokens)
        answer = query.run(capture=self.capture_mode if tokens is None else False)
        scope = "residual_core_" if tokens is not None else "residual_full_"
        for key, value in answer.work.items():
            if key == "minimum_heap_peak":
                self.work[scope+key] = max(self.work[scope+key], value)
            else:
                self.work[scope+key] += value
        # Checker records are not read by live repair; at most two frames
        # per deletion, no historical source/head/arc matrix.
        self.checker_queries.append((query.h, v, None if tokens is None else tuple(tokens),
                                     answer.minimum_pair_value))
        if tokens is None:
            self.work["residual_negative_input_visits" if answer.cut is not None
                      else "residual_positive_input_visits"] += answer.work["input_visits"]
            if answer.paths is not None:
                self.work["forest_replacements"] += 1
                self.work["forest_new_token_visits"] += len(answer.discovery)
                self.discovery = set(answer.discovery)
                self.work["forest_peak_tokens"] = max(self.work["forest_peak_tokens"], len(self.discovery))
                self.after_capture(answer, query)
        return answer

    def separated_repair(self, token):
        v = self.arcs[token][1]
        if v == self.root or v not in self.es.reachable():
            return False
        h = self.d[v]
        lower = 2*(self.es.level[v]-self.es.level[h])
        old = self.minimum_bounds.get(v)
        if old is not None and old[0] == h:
            lower = max(lower, old[1])
        answer = self.run_query(v, self.target_star(v))
        if answer.paths is None or answer.minimum_pair_value != lower:
            if answer.paths is not None:
                assert answer.minimum_pair_value >= lower
                self.work["minimum_core_not_globally_certified"] += 1
            answer = self.run_query(v)
        if answer.paths is None:
            self.last_negative = answer.cut, answer.scanned
            return False  # exact affected-parent fallback remains counted
        assert answer.minimum_pair_value >= lower
        self.minimum_bounds[v] = h, answer.minimum_pair_value
        assert len(self.minimum_bounds) <= len(self.vertices)
        self.work["minimum_bound_writes"] += 1
        self.last_minimum_answer = h, v, answer.minimum_pair_value
        paths = {t for path in answer.paths for t in path}
        for t in paths:
            self.admit(t)
        union = (self.certificate - {token}) | paths
        assert len(union) <= 4*max(0, len(self.d)-1)
        self.work["residual_union_input_slots"] += len(union)
        built, certificate = self.birth_certificate(tuple(sorted(union)))
        assert built == self.d
        self.certificate = certificate
        self.work["residual_positive_repairs"] += 1
        return True

    def report(self):
        return dict(super().report(), native_minimum_rank_queries=True,
                    distinct_last_arc_oracle=False, general_total_bound_closed=False)


def checker_minimum(actor, h, v, tokens=None):
    """Independent two-unit Bellman--Ford min flow; NEVER live selection."""
    adjacency = {(x, side): [] for x in actor.vertices for side in (0, 1)}

    def edge(u, w, cap, cost):
        adjacency[u].append([w, len(adjacency[w]), cap, cost])
        adjacency[w].append([u, len(adjacency[u])-1, 0, -cost])

    for x in actor.vertices:
        edge((x, 0), (x, 1), 2 if x in (h, v) else 1, 0)
    allowed = range(len(actor.arcs)) if tokens is None else tokens
    for token in allowed:
        if actor.active[token]:
            u, w = actor.arcs[token]
            edge((u, 1), (w, 0), 2, 1)
    source, sink, total = (h, 1), (v, 0), 0
    for _ in range(2):
        distance, parent = {source: (0, 0)}, {}
        for _ in range(len(adjacency)-1):
            changed = False
            for u in adjacency:
                if u not in distance:
                    continue
                for i, (w, _, cap, cost) in enumerate(adjacency[u]):
                    actor.work["checker_bellman_edge_visits"] += 1
                    if cap:
                        candidate = distance[u][0]+cost, distance[u][1]+1
                        if w not in distance or candidate < distance[w]:
                            distance[w], parent[w] = candidate, (u, i)
                            changed = True
            if not changed:
                break
        if sink not in distance:
            return None
        x, steps = sink, 0
        while x != source:
            u, i = parent[x]
            e = adjacency[u][i]
            e[2] -= 1
            adjacency[x][e[1]][2] += 1
            x, steps = u, steps+1
            assert steps <= len(adjacency)
        total += distance[sink][0]
    return total


def check_queries(actor):
    for h, v, tokens, value in actor.checker_queries:
        assert checker_minimum(actor, h, v, tokens) == value
        actor.work["checker_minimum_calls"] += 1
    if actor.checker_queries and actor.last_minimum_answer is not None:
        h, v, value = actor.last_minimum_answer
        # The last accepted answer must be globally exact, not merely
        # correct within a possibly more expensive sparse core.
        if (h, v) == actor.checker_queries[-1][:2]:
            assert checker_minimum(actor, h, v) == value
            actor.work["checker_global_minimum_calls"] += 1


def audit_word(vertices, arcs, word):
    actor = MinimumRepair(vertices, arcs, 0)
    actor.check()
    ledger = set()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor, ledger)
        check_queries(actor)
    return actor.report()


def temporal(t, eras):
    q, z = 1, 2
    tails = tuple(range(3, t+3))
    heads = tuple(range(t+3, t+eras+3))
    vertices = tuple(range(t+eras+3))
    arcs = [(0, q), (0, z)] + [(0, v) for v in heads] + [(q, v) for v in heads]
    arcs += [(q, u) for u in tails] + [(v, u) for u in tails for v in heads]
    arcs += [(u, other) for other in tails for u in tails if u != other]
    arcs += [(z, u) for u in tails] + [(u, v) for v in heads for u in tails]
    actor, repeated = MinimumRepair(vertices, arcs, 0), Counter()
    actor.check()
    flat, word = dict(actor.d), []
    for external in heads:
        v = actor.index[external]
        direct = next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)
        assert direct in actor.certificate
        choices = [direct]
        while choices:
            token = choices[0]
            assert token in actor.certificate
            actor.delete(token)
            actor.check()
            check_queries(actor)
            assert actor.d == flat
            assert actor.last_minimum_answer == (actor.root, v, 5)
            if actor.last_capture_source is not None:
                repeated[actor.last_capture_source, v, actor.last_capture_forbidden] += 1
            word.append(token)
            live = [e for e in actor.incoming[v] if actor.active[e]
                    and actor.names[actor.arcs[e][0]-1] in tails]
            choices = sorted(e for e in actor.certificate if e in live) if len(live) > 1 else []
            if len(live) > 1:
                assert choices
    assert len(word) == eras*t
    row = actor.report()
    assert row["residual_positive_input_visits"] <= eras*t*(eras+2*t+4)
    assert row["positive_discovery_record_visits"] <= 3*eras*t*(eras+2*t+4)
    return dict(row, t=t, eras=eras, word=word,
                checker_max_fixed_source_target_unit=max(repeated.values(), default=0),
                actual_D_always_flat=True, pair_optimum_always_five=True,
                positive_discovery_ratio=row.get("positive_discovery_record_visits", 0)/
                                         (len(arcs)*len(vertices)))


def focused_guards():
    seed = [(0, 1), (0, 2), (0, 4), (1, 3), (4, 3), (2, 3), (1, 4), (3, 4)]
    cases = {"upstream_root_zero": (tuple(range(5)), seed, [2]),
             "upstream_nonroot_source": (tuple(range(6)),
                                        [(0, 1)]+[(u+1, v+1) for u, v in seed], [3]),
             "isolated_self_loop": (tuple(range(3)), [(0, 1), (1, 1)], [0, 1]),
             "parallel_self_root_in": (tuple(range(4)),
                 [(0, 1), (0, 1), (0, 2), (1, 3), (2, 3),
                  (3, 1), (3, 3), (2, 0), (1, 2), (3, 2)],
                 [0, 1, 4, 6, 7, 2, 3, 8, 9, 5]),
             "nested_cut": (tuple(range(6)),
                 [(0, 1), (1, 2), (2, 3), (1, 4), (3, 4), (3, 5), (4, 5), (5, 4)], [3]),
             "positive_then_rank_collapse": (tuple(range(5)), seed, [2, 7, 6])}
    return {name: audit_word(*case) for name, case in cases.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261012)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_mincost_rank_results.json")
    args = parser.parse_args()
    rng, total = random.Random(args.seed), Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3, 10)
        arcs = [(u, v) for u in range(n) for v in range(n) if u != v and rng.random() < .35]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(total, audit_word(tuple(range(n)), arcs, word))
    result = dict(seed=args.seed, random_words=args.random_words, random=dict(total),
                  general_bound_closed=False,
                  focused_guards=focused_guards(),
                  temporal=[temporal(t, t) for t in (2, 3, 4, 6, 8, 12, 16)],
                  temporal_asymmetric=[temporal(4, 9), temporal(9, 4)])
    if args.exhaustive_four:
        all_arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        for mask in range(1 << len(all_arcs)):
            arcs = [e for i, e in enumerate(all_arcs) if mask >> i & 1]
            for token in range(len(arcs)):
                add_row(total, audit_word(tuple(range(4)), arcs, [token]))
        result["exhaustive_four"] = dict(total)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    keys = ("t", "forest_replacements", "residual_positive_input_visits",
            "positive_discovery_record_visits", "checker_max_fixed_source_target_unit")
    print(json.dumps(dict(status="PASS", random=result["random"],
                          temporal=[{k: row.get(k, 0) for k in keys}
                                    for row in result["temporal"]]), indent=2))


if __name__ == "__main__":
    main()
