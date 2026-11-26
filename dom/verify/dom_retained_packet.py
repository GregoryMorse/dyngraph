'''Native retained-offer producer with a proved partial-certificate packet.

No whole-bank fallback scan: keep TREE and grounded selected drivers, and
read ONLY Original incoming slots of ungrounded IN heads. The exact packet
completeness proof does not assume those heads' labels actually rise.
The remaining eager flat-star O(mn) bill is REFUTED, even on simple graphs
with a protected TREE (dom_live_group_attack.py). Exactness is preserved.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import NoOracle
from dom_retained_offer import MembershipIndex, RetainedOfferWave, checker


class RetainedPacketWave(RetainedOfferWave):
    def __init__(self, names, arcs, root=0):
        super().__init__(names, arcs, root)
        self.packet_stamp, self.packet_era = [0]*len(arcs), 0
        self.work['packet_dedup_slots_initialized'] += len(arcs)

    def _full(self, prefix):
        assert prefix == 'initial', 'whole-bank fallback entered packet mode'
        super()._full(prefix)

    def _repair_unresolved(self, grounded, points):
        self.packet_era += 1
        tokens = []
        kept = {}

        def keep(t):
            self.work['packet_dedup_tests'] += 1
            assert self.es.active[t]
            if self.packet_stamp[t] != self.packet_era:
                self.packet_stamp[t] = self.packet_era
                tokens.append(t)

        for t in self.es.tree_token.values():
            keep(t)
        for v in points:
            self.work['packet_point_seed_tests'] += 1
            if v == 0:
                continue
            if v in grounded:
                kept[v] = (self.gamma[v], self.gparent[v], self.driver[v])
                self.work['packet_grounded_descriptor_saves'] += 1
                tag = self.driver[v][3]
                if tag[0] == 'arc':
                    keep(tag[1])
                continue
            if v % 2:
                continue  # Fixed private copies need no Original input.
            self.work['packet_ungrounded_heads'] += 1
            head = v//2
            for t in self._incoming(head):
                self.star_reads[head] += 1
                self.work['packet_star_input_tests'] += 1
                if head in self.watched_heads:
                    self.work['watched_head_star_input_tests'] += 1
                tail = self.arcs[t][0]
                if self.es.active[t] and self.es.distance[tail] < self.es.limit:
                    keep(t)
        self.work['packet_input_tokens'] += len(tokens)
        self._solve_tokens(tokens, 'packet')
        # Keep paid, live grounded proofs. Native UNgrounded pointers still
        # form a subforest; every such chain ends at a grounded point, whose
        # kept chain never returns to the ungrounded set.
        for v, (value, q, driver) in kept.items():
            assert self.gamma[v] == value
            self.gparent[v], self.driver[v] = q, driver
            self.work['packet_grounded_descriptor_restores'] += 1


def staircase(k):
    '''All-parameter full-bank obstruction; chain tokens are never deleted.'''
    assert k >= 1
    names = tuple(range(k+1))
    arcs = [(u, v) for u in names for v in names if u < v]
    token = {e: i for i, e in enumerate(arcs)}
    word = [token[u, v] for u in range(k-1) for v in range(u+2, k+1)]
    assert len(arcs) == k*(k+1)//2 and len(word) == k*(k-1)//2
    return names, arcs, word


def support_checker(actor):
    '''POST-ANSWER rootedness, equality and actual current-path checks.'''
    tree = actor.es.tree
    parent = {0: None, 2*actor.root+1: 0}
    for v, p in tree.items():
        if p is not None:
            parent[2*v], parent[2*v+1] = 2*p+1, 2*v
    work, children = Counter(), {v: [] for v in parent}
    membership = MembershipIndex(parent, work)
    assert actor.gparent.keys() == actor.driver.keys() == parent.keys()-{0}
    for v, q in actor.gparent.items():
        u, head, cost, tag = actor.driver[v]
        assert head == v and q in parent and u in parent
        assert tag[0] != 'arc' or actor.es.active[tag[1]]
        assert membership.on_path(q, u, v)
        assert actor.gamma[q]+cost == actor.gamma[v]
        children[q].append(v)
    seen, todo = {0}, [0]
    for q in todo:
        for v in children[q]:
            assert v not in seen
            seen.add(v)
            todo.append(v)
    assert seen == parent.keys()
    actor.work['checker_support_vertex_tests'] += len(parent)
    for key, value in work.items():
        actor.work['checker_support_'+key] += value


def audit(names, arcs, word, root=0, watched=(), actor_class=RetainedPacketWave):
    trap_work = Counter()
    with NoOracle(trap_work):
        actor = actor_class(names, arcs, root)
    checker(actor)
    support_checker(actor)
    actor.watched_heads = frozenset(actor.index[v] for v in watched)
    events, watched_events = [], []
    for t in word:
        old_d, old_g = dict(actor.d), dict(actor.gamma)
        before = Counter(actor.work)
        before_reads = dict(actor.star_reads)
        with NoOracle(trap_work):
            actor.delete(t)
        # All following comparisons are POST-ANSWER observation, not a feed.
        checker(actor)
        support_checker(actor)
        shared = old_g.keys() & actor.gamma.keys()
        rises = sum(actor.gamma[v] > old_g[v] for v in shared)
        falls = sum(actor.gamma[v] < old_g[v] for v in shared)
        assert falls == 0
        rising_star, flat_star = 0, 0
        for head in actor.vertices:
            reads = actor.star_reads[head]-before_reads[head]
            if not reads:
                continue
            point = 2*head
            assert point in shared
            if actor.gamma[point] > old_g[point]:
                rising_star += reads
            else:
                flat_star += reads
        actor.work['observer_rising_star_input'] += rising_star
        actor.work['observer_flat_star_input'] += flat_star
        events.append(dict(
            token=t, flat_d=old_d == actor.d, point_rises=rises,
            wholebank_calls=actor.work['fallback_calls']-before['fallback_calls'],
            packet_calls=actor.work['packet_calls']-before['packet_calls'],
            ungrounded_heads=actor.work['packet_ungrounded_heads']-before['packet_ungrounded_heads'],
            packet_star=actor.work['packet_star_input_tests']-before['packet_star_input_tests'],
            rising_star=rising_star, flat_star=flat_star))
        watched_events.append(actor.work['watched_head_star_input_tests']-
                              before['watched_head_star_input_tests'])
    s = sum(actor.work[p+'_star_input_tests'] for p in ('root', 'interior', 'retry', 'packet'))
    assert s <= 4*len(arcs)*len(word)
    assert s == actor.work['observer_rising_star_input']+actor.work['observer_flat_star_input']
    assert actor.work['observer_rising_star_input'] <= 4*len(arcs)*len(names)
    assert actor.work['packet_input_tokens'] <= (
        2*len(names)*actor.work['packet_calls']+actor.work['packet_star_input_tests'])
    if actor_class is RetainedPacketWave:
        assert actor.work['fallback_calls'] == actor.work['fallback_bank_activity_tests'] == 0
        assert actor.work['packet_original_input_inspections'] == actor.work['packet_input_tokens']
    assert trap_work['live_oracle_calls'] == 0
    return dict(n=len(names), m=len(arcs), deletions=len(word), work=dict(actor.work),
                star_input_tests=s, events=events, watched_events=watched_events,
                flat_star_input_z=actor.work['observer_flat_star_input'],
                native_correct=True, linear_total_space=True, live_oracle_calls=0,
                wholebank_fallback_eliminated=actor_class is RetainedPacketWave,
                eager_star_bound_refuted=True, shared_entry_bound_open=True,
                general_bound_closed=False)


def check_staircase(k, old=False):
    names, arcs, word = staircase(k)
    row = audit(names, arcs, word, actor_class=RetainedOfferWave if old else RetainedPacketWave)
    assert all(e['point_rises'] == 2 and not e['flat_d'] for e in row['events'])
    if old:
        assert row['work']['fallback_calls'] == len(word)
        assert row['work']['fallback_bank_activity_tests'] == len(arcs)*len(word)
    else:
        assert row['flat_star_input_z'] == 0
        assert row['star_input_tests'] == 4*k*(k*k-1)//3
        assert row['work']['packet_input_tokens'] == k*(k-1)*(2*k-1)//3
    return dict(k=k, old_wholebank_constructor=old, **row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random', type=int, default=150)
    parser.add_argument('--max-n', type=int, default=14)
    parser.add_argument('--seed', type=int, default=20261076)
    parser.add_argument('--sizes', default='2,4,8,12,16,24')
    parser.add_argument('--exhaustive-four', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_retained_packet_results.json')
    args = parser.parse_args()
    from dom_firstoffer_shadow import family
    from dom_primary_splice import returning_family
    shadows = []
    for graded in (False, True):
        for t in map(int, args.sizes.split(',')):
            names, arcs, word, fan = family(t, t, graded)
            shadows.append(dict(t=t, graded=graded, **audit(names, arcs, word, watched=fan)))
    stairs = [check_staircase(k) for k in (2, 4, 8, 12, 16, 24, 32)]
    old_stairs = [check_staircase(k, old=True) for k in (4, 8, 12, 16)]
    pumps = []
    for k in (1, 2, 4, 8, 16):
        names, arcs, word, _ = returning_family(k)
        pumps.append(dict(k=k, **audit(names, arcs, word, root='r')))
    orders, order_rng = [], random.Random(20261074)
    for t in (2, 4, 8, 12):
        names, arcs, word, fan = family(t, t)
        shuffled = list(names)
        order_rng.shuffle(shuffled)
        for order_id, order in enumerate((tuple(reversed(names)),
                 tuple(fan)+tuple(v for v in names if v not in fan), tuple(shuffled))):
            orders.append(dict(t=t, order_id=order_id, **audit(order, arcs, word, watched=fan)))
    guards = [
        audit((0, 'a', ('b', 2)), [(0, 'a'), ('a', ('b', 2)),
              (0, ('b', 2)), (0, ('b', 2)), (('b', 2), ('b', 2))], [2, 0, 4, 1, 3]),
        audit(('a', 0, 'b'), [('a', 0), (0, 'b'), ('a', 'b'), ('b', 0)],
              [0, 3, 2, 1], root='a'),
        audit(tuple(range(129)), [(v, v+1) for v in range(128)]+[(0, 128)],
              [63, 128]+[v for v in range(128) if v != 63])]
    rng, aggregate, deletions = random.Random(args.seed), Counter(), 0
    for _ in range(args.random):
        n = rng.randrange(2, args.max_n+1)
        names = tuple(range(n))
        arcs = [(u, v) for u in names for v in names if rng.random() < .27]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row = audit(names, arcs, word)
        aggregate.update(row['work'])
        deletions += len(word)
    exhaustive = 0
    if args.exhaustive_four:
        pairs = [(u, v) for u in range(4) for v in range(4) if u != v]
        for mask in range(1 << len(pairs)):
            arcs = [p for i, p in enumerate(pairs) if mask >> i & 1]
            for token in range(len(arcs)):
                audit(tuple(range(4)), arcs, [token])
                exhaustive += 1
        assert exhaustive == 24576
    result = dict(seed=args.seed, random_words=args.random, random_deletions=deletions,
                  random_work=dict(aggregate), shadows=shadows, staircases=stairs,
                  old_staircases=old_stairs, pumps=pumps, order_rows=orders, guards=guards,
                  exhaustive_four_transitions=exhaustive,
                  producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  base_sha256=hashlib.sha256((ROOT / 'dom/dom_retained_offer.py').read_bytes()).hexdigest(),
                  live_oracle_calls=0, wholebank_fallback_eliminated=True,
                  eager_star_bound_refuted=True, shared_entry_bound_open=True,
                  general_bound_closed=False)
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', random_deletions=deletions,
                         output=str(args.output),
                         staircase_stars=[(r['k'],r['star_input_tests'],
                                           r['work'].get('packet_input_tokens',0)) for r in stairs],
                         shadow_stars=[(r['t'],r['graded'],r['star_input_tests'],
                                        r['work'].get('watched_head_star_input_tests',0)) for r in shadows],
                         flat_star_input_z=aggregate['observer_flat_star_input'],
                         general_bound_closed=False)))


if __name__ == '__main__':
    main()
