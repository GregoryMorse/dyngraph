'''Native active-pair catalog for retained DOM packet repair.

Empty ordered-pair groups retire once; representative cursors advance
once per physical token. Nonlast parallel deletions exchange selected
physical tokens in place, without changing the logical TREE/offer forest.
The eager flat LIVE-group O(mn) bill is REFUTED by the simple fixed-TREE
source comb in dom_live_group_attack.py. The catalog fixes only physical
token/dead-prefix input; it is not the shared component-entry reporter.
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
from dom_retained_packet import RetainedPacketWave, audit, checker, staircase, support_checker


class LiveGroupPacketWave(RetainedPacketWave):
    def __init__(self, names, arcs, root=0):
        super().__init__(names, arcs, root)
        self.token_live = [True]*len(self.arcs)
        self.owner, self.members, self.group_count, self.group_cursor = [], [], [], []
        self.group_prev, self.group_next = [], []
        self.group_first = {v: None for v in self.vertices}
        # Stable integer radix grouping: no unpriced pair dictionary.
        tokens = list(range(len(self.arcs)))
        for endpoint in (1,0):
            counts = [0]*(len(self.vertices)+1)
            for t in tokens:
                counts[self.arcs[t][endpoint]] += 1
                self.work['catalog_radix_token_tests'] += 1
            positions, total = [], 0
            for count in counts:
                positions.append(total)
                total += count
                self.work['catalog_radix_vertex_tests'] += 1
            ordered = [None]*len(tokens)
            for t in tokens:
                vertex = self.arcs[t][endpoint]
                ordered[positions[vertex]] = t
                positions[vertex] += 1
                self.work['catalog_radix_token_tests'] += 1
            tokens = ordered
        classes, count, previous = [0]*len(tokens), 0, None
        for t in tokens:
            pair = self.arcs[t]
            if pair != previous:
                count += 1
                previous = pair
            classes[t] = count-1
            self.work['catalog_pair_class_tests'] += 1
        last, by_class = dict(self.group_first), [None]*count
        for t, pair in enumerate(self.arcs):
            self.work['catalog_initial_token_tests'] += 1
            rank = classes[t]
            if by_class[rank] is None:
                g = by_class[rank] = len(self.members)
                head, prev = pair[1], last[pair[1]]
                self.members.append([])
                self.group_count.append(0)
                self.group_cursor.append(0)
                self.group_prev.append(prev)
                self.group_next.append(None)
                if prev is None:
                    self.group_first[head] = g
                else:
                    self.group_next[prev] = g
                last[head] = g
                self.work['catalog_initial_groups'] += 1
            g = by_class[rank]
            self.owner.append(g)
            self.members[g].append(t)
            self.group_count[g] += 1

    def _representative(self, g):
        assert self.group_count[g] > 0
        while not self.token_live[self.members[g][self.group_cursor[g]]]:
            self.group_cursor[g] += 1
            self.work['catalog_dead_member_advances'] += 1
        self.work['catalog_representative_reads'] += 1
        return self.members[g][self.group_cursor[g]]

    def _incoming(self, head):
        g = self.group_first[head]
        while g is not None:
            assert self.group_count[g] > 0
            self.work['catalog_live_group_yields'] += 1
            yield self._representative(g)
            g = self.group_next[g]

    def delete(self, token):
        assert self.token_live[token] and self.es.active[token]
        g, head = self.owner[token], self.arcs[token][1]
        self.token_live[token] = False
        self.group_count[g] -= 1
        self.work['catalog_token_deletions'] += 1
        if self.group_count[g] == 0:
            prev, following = self.group_prev[g], self.group_next[g]
            if prev is None:
                self.group_first[head] = following
            else:
                self.group_next[prev] = following
            if following is not None:
                self.group_prev[following] = prev
            self.group_prev[g] = self.group_next[g] = None
            self.work['catalog_group_retirements'] += 1
        else:
            representative = self._representative(g)
            self.work['catalog_nonlast_deletions'] += 1
            if self.es.parent_token[head] == token:
                # Same endpoints, same valid ES level. Leave the incoming
                # cursor at its old position; it only advances on repair.
                assert self.arcs[representative] == (self.es.parent[head], head)
                self.es.parent_token[head] = representative
                self.work['catalog_tree_token_exchanges'] += 1
            point = 2*head+1 if head == self.root else 2*head
            driver = self.driver.get(point)
            if driver is not None and driver[3][0] == 'arc' and driver[3][1] == token:
                u, v, cost, _ = driver
                self.driver[point] = (u, v, cost, ('arc', representative, 1))
                self.work['catalog_driver_token_exchanges'] += 1
        super().delete(token)
        assert self.work['catalog_dead_member_advances'] <= len(self.arcs)
        assert self.work['catalog_group_retirements'] <= len(self.members)


def catalog_checker(actor):
    '''Checker-only O(m+n) catalog census; never supplies a live feed.'''
    counts = [0]*len(actor.members)
    first = [None]*len(actor.members)
    for t, live in enumerate(actor.token_live):
        actor.work['checker_catalog_token_tests'] += 1
        assert live == actor.es.active[t]
        if live:
            g = actor.owner[t]
            counts[g] += 1
            if first[g] is None:
                first[g] = t
    assert counts == actor.group_count
    seen = set()
    for head in actor.vertices:
        prev, g = None, actor.group_first[head]
        while g is not None:
            actor.work['checker_catalog_group_tests'] += 1
            assert g not in seen and counts[g] > 0
            assert actor.group_prev[g] == prev
            assert actor.arcs[actor.members[g][0]][1] == head
            assert actor.members[g][actor.group_cursor[g]] == first[g]
            seen.add(g)
            prev, g = g, actor.group_next[g]
    assert seen == {g for g, count in enumerate(counts) if count}


def run(names, arcs, word, root=0, watched=(), compare_simple=False,
        actor_class=LiveGroupPacketWave):
    trap, events = Counter(), []
    with NoOracle(trap):
        actor = actor_class(names, arcs, root)
        old = RetainedPacketWave(names, arcs, root) if compare_simple else None
    actor.watched_heads = frozenset(actor.index[v] for v in watched)
    checker(actor)
    support_checker(actor)
    catalog_checker(actor)
    for t in word:
        before_g, before_reads = dict(actor.gamma), dict(actor.star_reads)
        before_work, before_parent = Counter(actor.work), actor.es.tree
        nonlast = actor.group_count[actor.owner[t]] > 1
        with NoOracle(trap):
            actor.delete(t)
            if old is not None:
                old.delete(t)
        checker(actor)
        support_checker(actor)
        catalog_checker(actor)
        rising, flat = 0, 0
        for head in actor.vertices:
            reads = actor.star_reads[head]-before_reads[head]
            if reads:
                v = 2*head
                assert v in actor.gamma and actor.gamma[v] >= before_g[v]
                if actor.gamma[v] > before_g[v]:
                    rising += reads
                else:
                    flat += reads
        actor.work['observer_rising_group_input'] += rising
        actor.work['observer_flat_group_input'] += flat
        if nonlast:
            assert actor.gamma == before_g and actor.es.tree == before_parent
            assert rising == flat == 0
            assert actor.work['packet_calls'] == before_work['packet_calls']
        if old is not None:
            assert actor.gamma == old.gamma and actor.d == old.d
            assert actor.gparent == old.gparent and actor.driver == old.driver
            assert actor.es.tree == old.es.tree
            assert actor.certificate == old.certificate
        events.append(dict(nonlast=nonlast, rising=rising, flat=flat))
    star = sum(actor.work[p+'_star_input_tests'] for p in ('root','interior','retry','packet'))
    assert star == actor.work['catalog_live_group_yields']
    assert star == actor.work['observer_rising_group_input']+actor.work['observer_flat_group_input']
    assert actor.work['observer_rising_group_input'] <= 4*len(actor.members)*len(names)
    assert actor.work['fallback_calls'] == actor.work['fallback_bank_activity_tests'] == 0
    assert trap['live_oracle_calls'] == 0
    return dict(n=len(names), m=len(arcs), groups=len(actor.members), deletions=len(word),
                work=dict(actor.work), events=events, live_oracle_calls=0,
                native_exact=True, linear_total_space=True, dead_group_input_eliminated=True,
                simple_state_equivalent=compare_simple,
                eager_flat_live_group_bound_refuted=True,
                shared_entry_bound_open=True, general_bound_closed=False)


def parallel_guard(p):
    arcs, word = [(0,1)]*(p+1), list(range(p))
    old = audit((0,1), arcs, word)
    assert old['flat_star_input_z'] == p*(p+3)//2
    new = run((0,1), arcs, word)
    w = new['work']
    assert w.get('catalog_live_group_yields',0) == 0
    assert w['catalog_dead_member_advances'] == p
    assert w['catalog_tree_token_exchanges'] == w['catalog_driver_token_exchanges'] == p
    assert w.get('packet_calls',0) == 0
    return dict(p=p, old_z=old['flat_star_input_z'], new=new)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random', type=int, default=150)
    parser.add_argument('--max-n', type=int, default=14)
    parser.add_argument('--seed', type=int, default=20261078)
    parser.add_argument('--exhaustive-four', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT/'dom/dom_live_group_packet_results.json')
    args = parser.parse_args()
    from dom_firstoffer_shadow import family
    from dom_primary_splice import returning_family
    parallel = [parallel_guard(p) for p in (1,2,4,8,16,32,64,128)]
    shadows = []
    for graded in (False,True):
        for t in (2,4,8,12,16,24):
            n,a,w,f = family(t,t,graded)
            shadows.append(dict(t=t,graded=graded,**run(n,a,w,watched=f,compare_simple=True)))
    stairs = []
    for k in (2,4,8,12,16,24,32):
        n,a,w = staircase(k)
        row = run(n,a,w,compare_simple=True)
        assert row['work']['observer_flat_group_input'] == 0
        assert row['work']['catalog_live_group_yields'] == 2*k*(k*k-1)//3
        stairs.append(dict(k=k,**row))
    pumps = []
    for k in (1,2,4,8,16):
        n,a,w,_ = returning_family(k)
        pumps.append(dict(k=k,**run(n,a,w,root='r',compare_simple=True)))
    guards = []
    for names,arcs,word,root in (
            ((7,0,9),[(7,0),(7,0),(0,9),(9,9),(9,7)], [0,3,1,2,4],7),
            (('r',0,('v',)), [('r',0),('r',0),(0,('v',)),(('v',),0)], [1,0,2,3],'r'),
            (tuple(range(129)),[(i,i+1) for i in range(128)], [64,0,127],0)):
        guards.append(run(names,arcs,word,root=root))
    rng, simple, multiple, simple_del, multiple_del = random.Random(args.seed), Counter(), Counter(), 0, 0
    for i in range(args.random):
        n = rng.randrange(2,args.max_n+1)
        names = tuple(range(n))
        arcs = [(u,v) for u in names for v in names if rng.random()<.27]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row = run(names,arcs,word,compare_simple=True)
        simple.update(row['work'])
        simple_del += len(word)
        duplicate = [e for e in arcs for _ in range(rng.randrange(1,4))]
        word = list(range(len(duplicate)))
        rng.shuffle(word)
        row = run(names,duplicate,word)
        multiple.update(row['work'])
        multiple_del += len(word)
    exhaustive = 0
    if args.exhaustive_four:
        pairs = [(u,v) for u in range(4) for v in range(4) if u!=v]
        for mask in range(1<<len(pairs)):
            arcs = [p for i,p in enumerate(pairs) if mask>>i&1]
            for t in range(len(arcs)):
                run(tuple(range(4)),arcs,[t],compare_simple=True)
                exhaustive += 1
        assert exhaustive == 24576
    result = dict(seed=args.seed, random_words=args.random,
                  simple_deletions=simple_del, multiple_deletions=multiple_del,
                  simple_work=dict(simple), multiple_work=dict(multiple),
                  exhaustive_four_transitions=exhaustive, parallel=parallel,
                  shadows=shadows, staircases=stairs,pumps=pumps,guards=guards,
                  producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  base_sha256=hashlib.sha256((ROOT/'dom/dom_retained_offer.py').read_bytes()).hexdigest(),
                  packet_sha256=hashlib.sha256((ROOT/'dom/dom_retained_packet.py').read_bytes()).hexdigest(),
                  eager_flat_live_group_bound_refuted=True,
                  shared_entry_bound_open=True, general_bound_closed=False)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',simple_deletions=simple_del,
                         multiple_deletions=multiple_del,
                         simple_z=simple['observer_flat_group_input'],
                         multiple_z=multiple['observer_flat_group_input'],
                         output=str(args.output),general_bound_closed=False)))


if __name__ == '__main__':
    main()
