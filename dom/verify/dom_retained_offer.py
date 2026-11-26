'''Native retained-offer repair, with an explicit UNPRICED full-wave fallback.

One global unit ES tree; O(n) selected offers; ordinary forward path queries.
No flow, dominator, SCC, snapshot or rebuilt circuit feeds an update.
This replaces first-separator restamping by actual offer-path validation.
It does NOT implement the global entering-offer reporter. A live retained
driver is tried first by a forward minimum query; otherwise component roots,
then interior points, then roots again receive EAGER incoming-star attempts.
A counted native static wave handles unresolved support or label rises.
ALL star input and fallback input remain visible/open in the theorem.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter, deque
import hashlib
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_cached_failure import OutsidePath, TreeIndex
from dom_frontier_wave import NoOracle
from dom_overlap_potential import parents_from_depths
from dom_overlap_wave import overlap_wave


class UnitES:
    '''Classic unit ES: each incoming cursor advances once per head level.'''
    def __init__(self, vertices, arcs, root, work):
        self.vertices, self.arcs, self.root, self.work = vertices, arcs, root, work
        self.limit, self.active = len(vertices), [True]*len(arcs)
        self.ins = {v: [] for v in vertices}
        self.out = {v: [] for v in vertices}
        for t, (u, v) in enumerate(arcs):
            self.ins[v].append(t)
            self.out[u].append(t)
            work['es_initial_incidence_tests'] += 1
        self.distance = {v: self.limit for v in vertices}
        self.distance[root] = 0
        self.order = [root]
        for u in self.order:
            for t in self.out[u]:
                work['es_initial_bfs_tests'] += 1
                v = arcs[t][1]
                if self.distance[v] == self.limit:
                    self.distance[v] = self.distance[u]+1
                    self.order.append(v)
        self.parent = {v: None for v in vertices}
        self.parent_token = {v: None for v in vertices}
        self.cursor = {v: 0 for v in vertices}
        for v in self.order:
            if v == root:
                continue
            for i, t in enumerate(self.ins[v]):
                work['es_initial_parent_tests'] += 1
                u = arcs[t][0]
                if self.distance[u]+1 == self.distance[v]:
                    self.parent[v], self.parent_token[v], self.cursor[v] = u, t, i
                    break
            assert self.parent[v] is not None

    @property
    def tree(self):
        self.work['es_tree_view_vertex_tests'] += len(self.order)
        return {v: self.parent[v] for v in self.order if self.distance[v] < self.limit}

    @property
    def tree_token(self):
        self.work['es_token_view_vertex_tests'] += len(self.order)
        return {v: self.parent_token[v] for v in self.order
                if v != self.root and self.distance[v] < self.limit}

    def delete(self, token):
        assert self.active[token]
        self.active[token] = False
        head = self.arcs[token][1]
        todo, queued = deque(), set()

        def enqueue(v):
            if v != self.root and self.distance[v] < self.limit and v not in queued:
                todo.append(v)
                queued.add(v)
                self.work['es_enqueues'] += 1

        if self.parent_token[head] == token:
            enqueue(head)
        while todo:
            v = todo.popleft()
            queued.remove(v)
            while self.cursor[v] < len(self.ins[v]):
                t = self.ins[v][self.cursor[v]]
                self.work['es_repair_incoming_tests'] += 1
                u = self.arcs[t][0]
                if self.active[t] and self.distance[u]+1 == self.distance[v]:
                    self.parent[v], self.parent_token[v] = u, t
                    break
                self.cursor[v] += 1
            else:
                self.parent[v], self.parent_token[v] = None, None
                self.distance[v] += 1
                self.cursor[v] = 0
                self.work['es_level_raises'] += 1
                for t in self.out[v]:
                    self.work['es_repair_outgoing_tests'] += 1
                    x = self.arcs[t][1]
                    if self.active[t] and self.parent_token[x] == t:
                        enqueue(x)
                enqueue(v)
        tree = self.tree
        assert all(p is None or self.distance[p]+1 == self.distance[v]
                   for v, p in tree.items())
        n, m = self.limit, len(self.arcs)
        assert self.work['es_level_raises'] <= n*n
        assert self.work['es_repair_incoming_tests'] <= 2*m*(n+1)
        assert self.work['es_repair_outgoing_tests'] <= m*n


class MembershipIndex(TreeIndex):
    def __init__(self, parent, work):
        super().__init__(parent, 0)
        self.work, self.depth = work, {}
        for v in self.order:
            p = self.parent[v]
            self.depth[v] = 0 if p is None else self.depth[p]+1
        work['forward_index_vertices'] += len(parent)

    def lca(self, u, v):
        while self.chain[u] != self.chain[v]:
            self.work['forward_lca_light_jumps'] += 1
            if self.depth[self.chain[u]] < self.depth[self.chain[v]]:
                u, v = v, u
            u = self.parent[self.chain[u]]
        return u if self.depth[u] <= self.depth[v] else v

    def distance(self, u, v):
        return self.depth[u]+self.depth[v]-2*self.depth[self.lca(u, v)]

    def on_path(self, q, u, v):
        self.work['selected_offer_membership_queries'] += 1
        return self.distance(u, v) == self.distance(u, q)+self.distance(q, v)


class GroundedPathMinimum(OutsidePath):
    '''Linear-space link-cut forward minimum; no inverse record reporter.'''
    def __init__(self, parent, work):
        super().__init__(parent, {v: (float('inf'), v) for v in parent}, work)
        self.reverse = {v: False for v in parent}
        work['path_minimum_vertices'] += len(parent)

    def _toggle(self, v):
        self.left[v], self.right[v] = self.right[v], self.left[v]
        self.reverse[v] = not self.reverse[v]

    def _push(self, v):
        if self.reverse[v]:
            for c in (self.left[v], self.right[v]):
                if c is not None:
                    self._toggle(c)
            self.reverse[v] = False

    def _splay(self, v):
        ancestors, x = [v], v
        while not self._auxroot(x):
            x = self.parent[x]
            ancestors.append(x)
        for x in reversed(ancestors):
            self._push(x)
        super()._splay(v)

    def ground(self, v, value):
        self._access(v)
        self.value[v] = (value, v)
        self._pull(v)
        self.work['grounded_path_point_updates'] += 1

    def query(self, u, v):
        self._access(u)
        self._toggle(u)
        self._access(v)
        self.work['grounded_path_queries'] += 1
        return self.minimum[v]


class RetainedOfferWave:
    def __init__(self, names, arcs, root=0):
        self.work = Counter()
        self.index = {v: i+1 for i, v in enumerate(names)}
        assert len(self.index) == len(names)
        self.names = {i: v for v, i in self.index.items()}
        self.vertices, self.root = tuple(self.names), self.index[root]
        self.arcs = tuple((self.index[u], self.index[v]) for u, v in arcs)
        self.watched_heads = frozenset()
        self.star_reads = {v: 0 for v in self.vertices}
        self.es = UnitES(self.vertices, self.arcs, self.root, self.work)
        self._full('initial')
        self._publish()

    def _full(self, prefix):
        tokens = []
        for t, live in enumerate(self.es.active):
            self.work[prefix+'_bank_activity_tests'] += 1
            if live:
                tokens.append(t)
        self._solve_tokens(tokens, prefix)

    def _solve_tokens(self, tokens, prefix):
        result = overlap_wave(self.vertices, self.arcs, tokens, self.root,
                              primary_tree=(self.es.tree, self.es.tree_token))
        self.gamma, self.gparent = dict(result.gamma), dict(result.gparent)
        self.driver = {v: result.aux_arcs[e] for v, e in result.gedge.items()}
        self.d = dict(result.d)
        self.work[prefix+'_calls'] += 1
        self.work[prefix+'_tokens'] += len(tokens)
        for key, value in result.work.items():
            self.work[prefix+'_'+key] += value

    def _repair_unresolved(self, grounded, points):
        self._full('fallback')

    def _incoming(self, head):
        return self.es.ins[head]

    def _interior_order(self, parent, children, roots):
        return sorted(parent)

    def _prepare_retention(self, parent):
        '''Optional native preconditioner; the preserved baseline is a no-op.'''
        return

    def _root_order(self, roots, parent):
        return sorted(roots)

    def _after_ground_component(self, start, grounded):
        '''Optional target notification; the preserved baseline is a no-op.'''
        return

    def _publish(self):
        self.certificate = set(self.es.tree_token.values())
        self.work['publish_selected_driver_tests'] += len(self.driver)
        self.certificate.update(tag[1] for _, _, _, tag in self.driver.values()
                                if tag[0] == 'arc')
        assert len(self.certificate) <= 2*(len(self.es.tree)-1)
        self.work['publish_certificate_active_tests'] += len(self.certificate)
        assert all(self.es.active[t] for t in self.certificate)

    def delete(self, token):
        old_d = dict(self.d)
        self.work['old_answer_vertex_copies'] += len(old_d)
        self.es.delete(token)
        tree = self.es.tree
        parent = {0: None, 2*self.root+1: 0}
        for v, p in tree.items():
            if p is not None:
                parent[2*v], parent[2*v+1] = 2*p+1, 2*v
        self.work['auxiliary_tree_vertex_writes'] += len(parent)
        self.work['retained_state_point_copy_tests'] += (
            len(self.gamma)+len(self.driver)+len(self.gparent))
        self.gamma = {v: self.gamma[v] for v in parent}
        self.driver = {v: e for v, e in self.driver.items() if v in parent}
        self.gparent = {v: q for v, q in self.gparent.items() if v in parent}
        self._prepare_retention(parent)
        membership = MembershipIndex(parent, self.work)
        paths = GroundedPathMinimum(parent, self.work)
        children, roots = {v: [] for v in parent}, []
        for v in parent:
            if v == 0:
                continue
            self.work['selected_offer_tests'] += 1
            q = self.gparent[v]
            u, head, cost, tag = self.driver[v]
            valid = q in parent and u in parent and head == v
            valid = valid and (tag[0] != 'arc' or self.es.active[tag[1]])
            valid = valid and self.gamma[q]+cost == self.gamma[v]
            if valid:
                valid = membership.on_path(q, u, head)
            if valid:
                children[q].append(v)
            else:
                self.work['selected_offer_breaks'] += 1
                roots.append(v)
        grounded = set()

        def ground(start):
            stack = [start]
            while stack:
                v = stack.pop()
                assert v not in grounded
                grounded.add(v)
                paths.ground(v, self.gamma[v])
                self.work['grounded_certificate_points'] += 1
                self.work['retained_child_pointer_tests'] += len(children[v])
                stack.extend(x for x in children[v] if self.gparent[x] == v and x not in grounded)
            self._after_ground_component(start, grounded)

        def attempt(v, phase):
            if v in grounded:
                return
            self.work[phase+'_attempts'] += 1
            if v % 2:
                q = v-1
                if q in grounded and self.gamma[q]+1 == self.gamma[v]:
                    self.gparent[v] = q
                    self.driver[v] = (q, v, 1, ('private', v//2, 1))
                    ground(v)
                return
            # Rebind a SURVIVING selected driver before opening its head star.
            # This is a forward query, not an inverse changed-record feed.
            u, head, cost, tag = self.driver[v]
            if u in parent and head == v and tag[0] == 'arc' and self.es.active[tag[1]]:
                self.work[phase+'_retained_driver_queries'] += 1
                value, q = paths.query(u, v)
                assert value >= self.gamma[v]
                if value == self.gamma[v]:
                    self.gparent[v] = q
                    self.driver[v] = (u, v, cost, ('arc', tag[1], 1))
                    self.work[phase+'_retained_driver_repairs'] += 1
                    ground(v)
                    return
            head_vertex = v//2
            for t in self._incoming(head_vertex):
                self.star_reads[head_vertex] += 1
                self.work[phase+'_star_input_tests'] += 1
                if head_vertex in self.watched_heads:
                    self.work['watched_head_star_input_tests'] += 1
                if not self.es.active[t]:
                    continue
                u = 2*self.arcs[t][0]+1
                if u not in parent:
                    continue
                value, q = paths.query(u, v)
                assert value >= self.gamma[v]
                if value == self.gamma[v]:
                    assert q in grounded
                    self.gparent[v], self.driver[v] = q, (u, v, 0, ('arc', t, 1))
                    self.work[phase+'_repairs'] += 1
                    ground(v)
                    break
        ground(0)
        for v in self._root_order(roots, parent):
            attempt(v, 'root')
        if len(grounded) < len(parent):
            # Explicit eager stand-in for Enter(C); ALL of its input is priced.
            for v in self._interior_order(parent, children, roots):
                if v != 0:
                    attempt(v, 'interior')
            for v in self._root_order(roots, parent):
                attempt(v, 'retry')
        assert len(grounded) <= len(parent)
        if len(grounded) == len(parent):
            depth = {v: 0 if v == self.root else self.gamma[2*v+1] for v in tree}
            self.d = parents_from_depths(tree, depth, self.root, self.work)
            self.work['retained_updates'] += 1
        else:
            self.work['unresolved_component_roots'] += sum(v not in grounded for v in roots)
            self._repair_unresolved(grounded, parent)
        self.work['true_parent_changes_observed'] += sum(
            v in old_d and old_d[v] != p for v, p in self.d.items())
        self.work['answer_comparison_tests'] += len(self.d)
        self.work['deletions'] += 1
        self._publish()

    def answer(self):
        return {self.names[v]: None if p is None else self.names[p]
                for v, p in self.d.items()}


def checker(actor):
    from dominators import tarjan_doms
    answer = actor.answer()
    for cert in (False, True):
        graph = {v: [] for v in actor.vertices}
        for t, (u, v) in enumerate(actor.arcs):
            actor.work['checker_bank_activity_tests'] += 1
            if actor.es.active[t] and (not cert or t in actor.certificate):
                graph[u].append(v)
        truth = dict(tarjan_doms(actor.root, graph, use_ds=False).pred)
        assert actor.d == truth, (actor.arcs, actor.d, truth, cert)
        actor.work['checker_dominator_calls'] += 1
        if not cert:
            children = {v: [] for v in truth}
            for v, p in truth.items():
                if p is not None:
                    children[p].append(v)
            depths, depth_order = {actor.root: 0}, [actor.root]
            for v in depth_order:
                for c in children[v]:
                    depths[c] = depths[v]+1
                    depth_order.append(c)
            expected = {0: 0}
            for v, d in depths.items():
                expected[2*v+1] = d
                if v != actor.root:
                    expected[2*v] = d-1
            assert actor.gamma == expected, (actor.gamma, expected)
            actor.work['checker_point_potential_tests'] += len(expected)
            distance, todo = {actor.root: 0}, [actor.root]
            for u in todo:
                for v in graph[u]:
                    actor.work['checker_es_arc_tests'] += 1
                    if v not in distance:
                        distance[v] = distance[u]+1
                        todo.append(v)
            assert actor.es.tree.keys() == distance.keys()
            assert all(actor.es.distance[v] == d for v, d in distance.items())
    assert actor.answer() == answer


def audit(names, arcs, word, root=0, watched=()):
    with NoOracle(Counter()) as trap:
        actor = RetainedOfferWave(names, arcs, root)
    checker(actor)
    watched_ids = {actor.index[v] for v in watched}
    actor.watched_heads = frozenset(watched_ids)
    events, watched_events = [], []
    for t in word:
        before = Counter(actor.work)
        old = actor.answer()
        with NoOracle(trap.work):
            actor.delete(t)
        checker(actor)
        watched_events.append(actor.work['watched_head_star_input_tests']-
                              before['watched_head_star_input_tests'])
        events.append((actor.work['fallback_calls']-before['fallback_calls'],
                       old == actor.answer(), actor.work['selected_offer_breaks']-before['selected_offer_breaks']))
    assert trap.work['live_oracle_calls'] == 0
    star_input = sum(actor.work[p+'_star_input_tests'] for p in ('root', 'interior', 'retry'))
    assert star_input <= 3*len(arcs)*len(word)
    assert actor.work['fallback_bank_activity_tests'] == len(arcs)*actor.work['fallback_calls']
    assert actor.work['selected_offer_tests'] <= 2*len(names)*len(word)
    assert actor.work['grounded_certificate_points'] <= 2*len(names)*len(word)
    return dict(n=len(names), m=len(arcs), deletions=len(word),
                work=dict(actor.work), events=events, live_oracle_calls=0,
                star_input_tests=star_input,
                fallback_bank_activity_tests=actor.work['fallback_bank_activity_tests'],
                watched_star_input_by_deletion=watched_events,
                native_producer_correct=True, linear_live_state=True,
                fallback_input_unpriced=True, all_star_input_unpriced=True,
                general_bound_closed=False)


def path_minimum_guard(seed=20261073, trees=50, steps=250):
    '''Independent unit check: no dominator or wave computation involved.'''
    rng, work, queries = random.Random(seed), Counter(), 0
    for _ in range(trees):
        n = rng.randrange(2, 100)
        parent = {0: None, **{v: rng.randrange(v) for v in range(1, n)}}
        tree = MembershipIndex(parent, work)
        paths = GroundedPathMinimum(parent, work)
        value = {v: (float('inf'), v) for v in parent}
        for _ in range(steps):
            if rng.random() < .4:
                v, cost = rng.randrange(n), rng.randrange(10)
                paths.ground(v, cost)
                value[v] = (cost, v)
            u, v = rng.randrange(n), rng.randrange(n)
            ancestors, x = [], u
            while x is not None:
                ancestors.append(x)
                x = parent[x]
            old, suffix, x = set(ancestors), [], v
            while x not in old:
                suffix.append(x)
                x = parent[x]
            explicit = ancestors[:ancestors.index(x)+1]+suffix
            assert paths.query(u, v) == min(value[q] for q in explicit)
            assert tree.lca(u, v) == x
            for q in (u, v, rng.randrange(n)):
                assert tree.on_path(q, u, v) == (q in explicit)
            queries += 1
    return dict(trees=trees, queries=queries, work=dict(work),
                independent_forward_path_minimum_exact=True)


def exhaustive_four():
    pairs = [(u, v) for u in range(4) for v in range(4) if u != v]
    tests = 0
    for mask in range(1 << len(pairs)):
        arcs = [p for i, p in enumerate(pairs) if mask >> i & 1]
        for token in range(len(arcs)):
            audit(tuple(range(4)), arcs, [token])
            tests += 1
    assert tests == 24576
    return dict(transitions=tests, root_zero_and_unreachable_covered=True,
                general_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random', type=int, default=150)
    parser.add_argument('--max-n', type=int, default=14)
    parser.add_argument('--seed', type=int, default=20261072)
    parser.add_argument('--sizes', default='2,4,8,12,16,24')
    parser.add_argument('--exhaustive-four', action='store_true')
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_retained_offer_results.json')
    args = parser.parse_args()
    from dom_firstoffer_shadow import family
    from dom_primary_splice import returning_family
    path_guard = path_minimum_guard()
    rows, order_rows = [], []
    for graded in (False, True):
        for t in map(int, args.sizes.split(',')):
            names, arcs, word, fan = family(t, t, graded)
            row = audit(names, arcs, word, watched=fan)
            # Locked finite laws, NOT an all-parameter charging theorem.
            if t > 1:
                assert row['work']['fallback_calls'] == 1
                assert row['work']['watched_head_star_input_tests'] == 2*t*(t+1)
                assert [i for i, e in enumerate(row['events']) if e[0]] == [1+(t-1)*t]
            assert all(e[1] for e in row['events'])
            rows.append(dict(t=t, graded=graded, **row))
    order_rng = random.Random(20261074)
    for t in (2, 4, 8, 12):
        names, arcs, word, fan = family(t, t)
        orders = [tuple(reversed(names)), tuple(fan)+tuple(v for v in names if v not in fan)]
        shuffled = list(names)
        order_rng.shuffle(shuffled)
        orders.append(tuple(shuffled))
        for order_id, order in enumerate(orders):
            order_rows.append(dict(t=t, order_id=order_id, **audit(order, arcs, word, watched=fan)))
    pumps = []
    for k in (1, 2, 4, 8, 16):
        names, arcs, word, _ = returning_family(k)
        pumps.append(dict(k=k, **audit(names, arcs, word, root='r')))
    guards = [
        audit((0, 'a', ('b', 2)), [(0, 'a'), ('a', ('b', 2)),
              (0, ('b', 2)), (0, ('b', 2)), (('b', 2), ('b', 2))], [2, 0, 4, 1, 3]),
        audit(('a', 0, 'b'), [('a', 0), (0, 'b'), ('a', 'b'), ('b', 0)],
              [0, 3, 2, 1], root='a'),
        audit(tuple(range(129)), [(v, v+1) for v in range(128)]+[(0, 128)],
              [63, 128]+[v for v in range(128) if v != 63])]
    quiet_names = tuple(range(12))
    quiet_arcs = [(0,11),(1,4),(1,7),(1,8),(2,0),(2,3),(2,6),(2,9),
                  (3,1),(3,8),(3,10),(3,11),(4,2),(4,4),(4,8),(4,9),
                  (4,10),(4,11),(5,7),(6,9),(6,10),(7,0),(7,2),(7,3),
                  (7,5),(7,9),(8,4),(8,6),(9,3),(9,4),(9,5),(10,0),
                  (10,1),(10,2),(10,3),(10,6),(10,7),(10,10),(11,0),
                  (11,1),(11,4)]
    quiet_word = [15,29,8,36,17,16,11,20,37,25,12]
    quiet = audit(quiet_names, quiet_arcs, quiet_word)
    assert quiet['events'][-1] == (1, True, 5)
    rng, aggregate, deletions = random.Random(args.seed), Counter(), 0
    flat_fallbacks, refuter = 0, None
    for word_id in range(args.random):
        n = rng.randrange(2, args.max_n+1)
        names = tuple(range(n))
        arcs = [(u, v) for u in names for v in names if rng.random() < .27]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row = audit(names, arcs, word)
        aggregate.update(row['work'])
        deletions += len(word)
        for step, (fallback, flat, breaks) in enumerate(row['events']):
            if fallback and flat:
                flat_fallbacks += 1
                if refuter is None:
                    refuter = dict(word_id=word_id, names=names, arcs=arcs,
                                   prefix=word[:step+1], breaks=breaks)
    result = dict(seed=args.seed, random_words=args.random, random_deletions=deletions,
                  producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  wave_sha256=hashlib.sha256((ROOT / 'dom/dom_overlap_wave.py').read_bytes()).hexdigest(),
                  random_work=dict(aggregate), flat_fallbacks=flat_fallbacks,
                  first_flat_fallback=refuter, rows=rows, pumps=pumps,
                  order_rows=order_rows, guards=guards, quiet_guard=quiet,
                  path_minimum_guard=path_guard,
                  exhaustive_four=exhaustive_four() if args.exhaustive_four else None,
                  maintained_unit_es=True, snapshot_calls=0, live_oracle_calls=0,
                  native_producer_correct=True, linear_live_state=True,
                  all_star_input_unpriced=True, fallback_input_unpriced=True,
                  general_bound_closed=False)
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', random_deletions=deletions,
                         flat_fallbacks=flat_fallbacks, output=str(args.output),
                         rows=[(r['t'], r['graded'], r['work'].get('fallback_calls', 0),
                                r['work'].get('root_star_input_tests', 0)) for r in rows],
                         general_bound_closed=False)))


if __name__ == '__main__':
    main()
