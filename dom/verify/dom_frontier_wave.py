"""Native two-wave head-frontier repair, general digraphs, linear space.

Initial construction uses all physical arc groups ONCE. A support hit
solves C-delta plus the deleted head's star, then completes just the
heads whose candidate immediate parent changed. One second native wave
is exact, by monotone ancestry and the original parent property.

True-change star volume is O(mn). The unchanged first-offer policy has
Theta(mn^2) unrealized-frontier input on the legal source-shadow family.
The explicit conditional bill remains valid; this constructor is NOT a
route to the general decremental headline bound.
No flow, dominator oracle or truth-diff feed enters a live update.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_overlap_wave import overlap_wave


class NoOracle:
    """Throwing traps cover the whole initial/update boundary."""
    def __init__(self, work):
        self.work = work

    def __enter__(self):
        import dominators
        import dom_overlap_potential
        self.dom, self.flow = dominators, dom_overlap_potential
        self.saved = self.dom.tarjan_doms, self.flow.minimum_overlap

        def banned(*args, **kw):
            self.work['live_oracle_calls'] += 1
            raise AssertionError('oracle entered initial/update boundary')

        self.dom.tarjan_doms = self.flow.minimum_overlap = banned
        return self

    def __exit__(self, *exc):
        self.dom.tarjan_doms, self.flow.minimum_overlap = self.saved


class FrontierWave:
    def __init__(self, names, original_arcs, root=0):
        self.index = {v: i+1 for i, v in enumerate(names)}
        self.vertices, self.root = tuple(self.index.values()), self.index[root]
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in original_arcs)
        self.active = [True]*len(self.arcs)
        self.groups, self.owner, by_pair = [], [], {}
        self.head_groups = {v: [] for v in self.vertices}
        self.work = Counter()
        for t, pair in enumerate(self.arcs):
            if pair not in by_pair:
                by_pair[pair] = len(self.groups)
                self.head_groups[pair[1]].append(len(self.groups))
                self.groups.append([])
            g = by_pair[pair]
            self.groups[g].append(t)
            self.owner.append(g)
            self.work['group_input_inspections'] += 1
        self.count = [len(g) for g in self.groups]
        self.cursor = [0]*len(self.groups)
        tokens = []
        for g in range(len(self.groups)):
            self.work['initial_group_tests'] += 1
            tokens.append(self.representative(g))
        self.depth, self.d, self.certificate = self.compile(tokens, 'initial')
        self.trace = []

    def representative(self, g):
        assert self.count[g]
        while not self.active[self.groups[g][self.cursor[g]]]:
            self.cursor[g] += 1
            self.work['representative_dead_advances'] += 1
        return self.groups[g][self.cursor[g]]

    def star(self, head, category):
        tokens = []
        for g in self.head_groups[head]:
            self.work[category+'_group_tests'] += 1
            if self.count[g]:
                tokens.append(self.representative(g))
        self.work[category+'_live_tokens'] += len(tokens)
        return tokens

    def compile(self, tokens, category):
        tokens = tuple(tokens)
        result = overlap_wave(self.vertices, self.arcs, tokens, self.root)
        self.work[category+'_calls'] += 1
        self.work[category+'_packet_tokens'] += len(tokens)
        self.work['max_packet_tokens'] = max(self.work['max_packet_tokens'], len(tokens))
        for key, value in result.work.items():
            name = category+'_'+key
            if key.startswith('max_') or key.endswith('peak'):
                self.work[name] = max(self.work[name], value)
            else:
                self.work[name] += value
        return result.depth, result.d, result.certificate

    def delete(self, token):
        assert self.active[token]
        self.active[token] = False
        self.count[self.owner[token]] -= 1
        self.work['deletions'] += 1
        if token not in self.certificate:
            self.work['intact_certificate_deletions'] += 1
            self.trace.append((token, 'intact', 0, 0))
            return

        self.work['certificate_hits'] += 1
        old_d, old_depth = self.d, self.depth
        head = self.arcs[token][1]
        packet = self.certificate-{token}
        packet.update(self.star(head, 'seed_star'))
        depth, candidate, certificate = self.compile(sorted(packet), 'first')
        first_reachable = frozenset(candidate)
        frontier = []
        for v, parent in candidate.items():
            self.work['candidate_parent_tests'] += 1
            if v != self.root and parent != old_d[v]:
                self.work['first_frontier_heads'] += 1
                if v != head:
                    frontier.append(v)
        for v in frontier:
            packet.update(self.star(v, 'frontier_star'))
        if frontier:
            depth, candidate, certificate = self.compile(sorted(packet), 'second')
            self.work['two_wave_updates'] += 1
        else:
            self.work['one_wave_updates'] += 1
        assert frozenset(candidate) == first_reachable
        assert all(depth[v] >= old_depth[v] for v in candidate)
        # Exactness follows from frontier completion, BEFORE any checker.
        realized = unrealized = 0
        for v in frontier:
            mass = len(self.head_groups[v])
            if candidate[v] != old_d[v]:
                realized += 1
                self.work['realized_frontier_mass'] += mass
            else:
                unrealized += 1
                self.work['unrealized_frontier_mass'] += mass
        self.work['realized_frontier_heads'] += realized
        self.work['unrealized_frontier_heads'] += unrealized
        self.work['true_parent_changes'] += sum(candidate[v] != old_d[v] for v in candidate)
        self.work['true_depth_rise'] += sum(depth[v]-old_depth[v] for v in candidate)
        self.work['terminal_vertices'] += len(old_d)-len(candidate)
        self.depth, self.d, self.certificate = depth, candidate, certificate
        self.trace.append((token, 'repair', realized, unrealized))
        assert len(self.certificate) <= 2*(len(candidate)-1)

    def check(self):
        """All maps/support are fixed before this independent checker."""
        from dominators import tarjan_doms
        graph = {v: [] for v in self.vertices}
        cert = {v: [] for v in self.vertices}
        for t, (u, v) in enumerate(self.arcs):
            self.work['checker_input_activity_tests'] += 1
            if self.active[t]:
                graph[u].append(v)
        for t in self.certificate:
            assert self.active[t]
            u, v = self.arcs[t]
            cert[u].append(v)
        expected = dict(tarjan_doms(self.root, graph, use_ds=False).pred)
        assert self.d == expected
        assert dict(tarjan_doms(self.root, cert, use_ds=False).pred) == expected
        expected_depth = {self.root: 0}
        for v in expected:
            chain, q = [], v
            while q not in expected_depth:
                chain.append(q)
                q = expected[q]
                self.work['checker_depth_parent_tests'] += 1
            for q in reversed(chain):
                expected_depth[q] = expected_depth[expected[q]]+1
        assert self.depth == expected_depth
        self.work['checker_dominator_calls'] += 2
        assert self.work['frontier_star_group_tests'] == (
            self.work['realized_frontier_mass']+self.work['unrealized_frontier_mass'])
        assert self.work['realized_frontier_mass'] <= len(self.arcs)*len(self.vertices)
        assert self.work['representative_dead_advances'] <= len(self.arcs)
        assert self.work['first_calls'] == self.work['certificate_hits']
        assert self.work['second_calls'] <= self.work['first_calls']

    def report(self):
        return dict(self.work, n=len(self.vertices), m=len(self.arcs),
                    simultaneous_state_scope='original-bank-plus-one-packet-no-head-matrices',
                    native_online=True, unconditional_full_bank_fallbacks=0,
                    selected_packet_may_equal_full_graph=True,
                    general_bound_closed=False, unrealized_frontier_bound_proved=False)


def audit_word(names, arcs, word, root=0):
    traps = Counter()
    with NoOracle(traps):
        actor = FrontierWave(names, arcs, root)
    actor.check()
    for t in word:
        with NoOracle(traps):
            actor.delete(t)
        actor.check()
    result = actor.report()
    result['live_oracle_calls'] = traps['live_oracle_calls']
    return result


def aggregate(total, row):
    for key, value in row.items():
        if isinstance(value, int) and not isinstance(value, bool):
            if key.startswith('max_') or '_max_' in key or key.endswith('peak'):
                total[key] = max(total[key], value)
            else:
                total[key] += value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random-words', type=int, default=100)
    parser.add_argument('--max-n', type=int, default=11)
    parser.add_argument('--seed', type=int, default=20261061)
    parser.add_argument('--exhaustive-four', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_frontier_wave_results.json')
    args = parser.parse_args()
    rng, total = random.Random(args.seed), Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3, args.max_n+1)
        arcs = [(u, v) for u in range(n) for v in range(n) if rng.random() < .30]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        aggregate(total, audit_word(tuple(range(n)), arcs, word))
    guards = dict(
        boundary=audit_word(tuple(range(5)), [(0,1),(0,2),(1,3),(1,4),(2,4),(3,4)], [3]),
        parallel=audit_word(tuple(range(4)), [(0,1),(0,1),(0,2),(1,3),(2,3),(3,1),(3,3)], [0,1,4]),
        mixed=audit_word(('root',0,'z',7), [('root',0),('root','z'),(0,7),('z',7),(7,0)], [0,3], 'root'),
        deep=audit_word(tuple(range(65)), [(v,v+1) for v in range(64)]+[(0,33)], [64]),
    )
    result = dict(seed=args.seed, random_words=args.random_words, random=dict(total),
                  guards=guards, general_bound_closed=False)
    if args.exhaustive_four:
        base = [(u,v) for u in range(4) for v in range(4) if u != v]
        total = Counter()
        for mask in range(1 << len(base)):
            arcs = [e for i,e in enumerate(base) if mask >> i & 1]
            for t in range(len(arcs)):
                aggregate(total, audit_word(tuple(range(4)), arcs, [t]))
        result['exhaustive_four'] = dict(total)
        assert total['deletions'] == 24576
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', deletions=result['random'].get('deletions',0),
        hits=result['random'].get('certificate_hits',0),
        realized_mass=result['random'].get('realized_frontier_mass',0),
        unrealized_mass=result['random'].get('unrealized_frontier_mass',0),
        exhaustive=result.get('exhaustive_four',{}).get('deletions',0),
        general_bound_closed=False), indent=2))


if __name__ == '__main__':
    main()
