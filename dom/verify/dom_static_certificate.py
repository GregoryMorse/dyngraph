"""Priced native semidominator certificate compiler (general digraphs).

Original-token DFS + simple LT link/eval + a rollback depth segment tree
for EXACT relative dominators, then Georgiadis--Tarjan Algorithm 8.
O((N+M) log(N+1)) time, O(N+M) workspace. No low-high reference solver,
iterative dominator solve, pair oracle, or source/family matrix is used.
Published construction: https://arxiv.org/pdf/1210.8303, Section 6.2.
This closes positive SPARSE-union compilation, not general discovery or
the negative actor's retained-H recomputations.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_level_rows import RankGatedRepair
from dom_head_completion import add_row
from dom_mincost_rank import check_queries
from dom_residual_rank import verify_charge


class DepthMinimum:
    def __init__(self, n, work):
        self.base, self.work = 1, work
        while self.base < max(n, 1):
            self.base *= 2
        self.inf = n+1, n+1
        self.tree = [self.inf]*(2*self.base)

    def set(self, depth, value):
        x = self.base+depth
        self.tree[x] = value
        self.work["depth_point_updates"] += 1
        while x > 1:
            x //= 2
            self.tree[x] = min(self.tree[2*x], self.tree[2*x+1])
            self.work["depth_update_nodes"] += 1

    def minimum(self, start, end):
        assert start < end
        lo, hi, value = start+self.base, end+self.base, self.inf
        self.work["depth_range_queries"] += 1
        while lo < hi:
            self.work["depth_query_nodes"] += 1
            if lo & 1:
                value, lo = min(value, self.tree[lo]), lo+1
            if hi & 1:
                hi -= 1
                value = min(value, self.tree[hi])
            lo, hi = lo//2, hi//2
        return value


@dataclass
class Certificate:
    d: dict
    btoken: dict
    rtoken: dict
    work: Counter
    dfs_parent: dict
    semi: dict
    relative: dict

    @property
    def tokens(self):
        return set(self.btoken.values()) | set(self.rtoken.values())


def compile_certificate(vertices, arcs, tokens, root):
    """Native producer on precisely the SUPPLIED original token vector.

    Caller owns input ordering and token activity. Integer zero is a
    legitimate original token AND a legitimate root/vertex identifier.
    """
    work = Counter()
    outgoing, incoming = {v: [] for v in vertices}, {v: [] for v in vertices}
    for token in tokens:
        u, v = arcs[token]
        outgoing[u].append(token)
        incoming[v].append(token)
        work["input_slots"] += 1
    work["vertex_seeds"] += len(outgoing)
    order, pre, parent = [root], {root: 1}, {root: None}
    tree_token, depth, leave, kids = {}, {root: 0}, {}, {root: []}
    stack = [(root, iter(outgoing[root]))]
    while stack:
        u, iterator = stack[-1]
        for token in iterator:
            work["dfs_input_visits"] += 1
            v = arcs[token][1]
            if v not in pre:
                pre[v], parent[v], tree_token[v] = len(order)+1, u, token
                depth[v], kids[v] = depth[u]+1, []
                kids[u].append(v)
                order.append(v)
                stack.append((v, iter(outgoing[v])))
                break
        else:
            leave[u] = len(order)+1
            stack.pop()
    semi, link, label = dict(pre), {v: None for v in pre}, {v: v for v in pre}
    last_arc = {}

    def evaluate(u):
        work["link_eval_calls"] += 1
        if link[u] is None:
            return u
        trail, x = [], u
        while link[x] is not None and link[link[x]] is not None:
            trail.append(x)
            x = link[x]
            work["link_eval_walks"] += 1
        for x in reversed(trail):
            above = link[x]
            if semi[label[above]] < semi[label[x]]:
                label[x] = label[above]
            link[x] = link[above]
            work["link_eval_compressions"] += 1
        return label[u]

    for v in reversed(order[1:]):
        best = None
        for token in incoming[v]:
            work["semi_input_visits"] += 1
            u = arcs[token][0]
            if u not in pre:
                continue
            if pre[u] <= pre[v]:
                # Use the vertex NUMBER, not its mutable/current semi.
                # In particular a self-loop cannot inherit v's new semi
                # and replace a genuine last-arc witness.
                candidate = pre[u]
            else:
                representative = evaluate(u)
                assert pre[representative] > pre[v]
                candidate = semi[representative]
            rank = 0 if pre[u] > pre[v] else (2 if u == parent[v] else 1)
            key = candidate, rank, token
            if best is None or key < best:
                best = key
        assert best is not None and best[0] < pre[v]
        semi[v], last_arc[v] = best[0], best[2]
        link[v] = parent[v]
        work["link_operations"] += 1

    # The active depth array holds exactly ONE DFS root path. Point
    # rollback on exit uses O(n) space, not binary-lifting O(n log n).
    minimum, relative = DepthMinimum(len(order), work), {}
    todo = [(root, False)]
    while todo:
        v, exiting = todo.pop()
        if exiting:
            minimum.set(depth[v], minimum.inf)
            continue
        minimum.set(depth[v], (semi[v], pre[v]))
        if v != root:
            sd = order[semi[v]-1]
            assert pre[sd] < pre[v] < leave[sd]
            value, number = minimum.minimum(depth[sd]+1, depth[v]+1)
            relative[v] = order[number-1]
            assert value == semi[relative[v]]
            assert pre[relative[v]] <= pre[v] < leave[relative[v]]
        todo.append((v, True))
        todo.extend((child, False) for child in reversed(kids[v]))

    d, btoken, rtoken = {root: None}, {}, {}
    for v in order[1:]:
        rd = relative[v]
        direct = semi[v] == semi[rd]
        d[v] = order[semi[v]-1] if direct else d[rd]
        # The exact path argmin rd, not LT's merely equivalent idom
        # shortcut, is essential to the published coloring theorem.
        # The published test compares PARENT VERTICES, not tokens.
        # Parallel originals can have the same tree-parent tail.
        blue = direct or arcs[btoken[rd]][0] == parent[rd]
        btoken[v], rtoken[v] = ((last_arc[v], tree_token[v]) if blue
                               else (tree_token[v], last_arc[v]))
        work["color_vertices"] += 1

    # Shortcut BOTH original trees to any existing immediate-parent
    # arc. This only removes path vertices; it preserves independence.
    for v in order[1:]:
        for token in incoming[v]:
            work["direct_parent_input_visits"] += 1
            if arcs[token][0] == d[v]:
                btoken[v] = rtoken[v] = token
                break
    result = Certificate(d, btoken, rtoken, work, parent, semi, relative)
    assert len(result.tokens) <= 2*(len(order)-1)
    # Every output token was read from a supplied incidence list; do
    # not add an unpriced repeated linear membership test here.
    return result


def check_certificate(vertices, arcs, tokens, root, result):
    """Independent post-answer LT and path-intersection CHECKER only."""
    from dominators import tarjan_doms
    # Private positive IDs isolate the existing LT zero sentinel.
    ids = {v:i+1 for i,v in enumerate(vertices)}
    graph = {ids[v]:[] for v in vertices}
    allowed = set(tokens)
    for token in tokens:
        u,v = arcs[token]
        graph[ids[u]].append(ids[v])
    truth = dict(tarjan_doms(ids[root], graph, use_ds=False).pred)
    reverse = {i:v for v,i in ids.items()}
    truth = {reverse[v]:None if p is None else reverse[p] for v,p in truth.items()}
    assert result.d == truth
    assert result.tokens <= allowed
    def path(parents, v):
        seen = set()
        while v is not None:
            assert v not in seen
            seen.add(v)
            v = parents[v]
        assert root in seen
        return seen
    b = {root:None} | {v:arcs[t][0] for v,t in result.btoken.items()}
    r = {root:None} | {v:arcs[t][0] for v,t in result.rtoken.items()}
    for v in truth:
        assert path(b,v) & path(r,v) == path(truth,v)
        # Check EXACT rdom against an intentionally linear path walk.
        if v != root:
            x, choices = v, []
            pre = {u:i+1 for i,u in enumerate(result.dfs_parent)}
            while pre[x] > result.semi[v]:
                choices.append(x)
                x = result.dfs_parent[x]
            assert result.relative[v] == min(choices, key=lambda u:(result.semi[u],pre[u]))


class NativeRankRepair(RankGatedRepair):
    def separated_repair(self, token):
        self._positive_compilation = True
        try:
            return super().separated_repair(token)
        finally:
            self._positive_compilation = False

    def birth_certificate(self, tokens, initial=False):
        assert all(self.active[t] for t in tokens)
        self.work["producer_certificate_activity_visits"] += len(tokens)
        result = compile_certificate(self.vertices, self.arcs, tokens, self.root)
        scope = "initial_" if initial else ("positive_" if getattr(self, "_positive_compilation", False)
                                            else "negative_")
        if scope == "positive_":
            assert len(tokens) <= 4*len(self.vertices)
        for key,value in result.work.items():
            self.work["native_compiler_"+scope+key] += value
        self.work["producer_certificate_births"] += 1
        self.work["producer_certificate_input_slots"] += len(tokens)
        self.work["producer_static_dom_calls"] += 1
        self.work["initial_static_dom_calls"] += int(initial)
        self._checker_last_compilation = tokens, result
        return dict(result.d), result.tokens

    def check(self):
        super().check()
        tokens,result = self._checker_last_compilation
        check_certificate(self.vertices, self.arcs, tokens, self.root, result)
        self.work["checker_native_certificate_calls"] += 1
        assert self.work["native_compiler_positive_input_slots"] <= 4*len(self.vertices)*len(self.arcs)

    def report(self):
        return dict(super().report(), native_static_compiler=True,
                    positive_union_compression_bound_closed=True,
                    negative_compilation_cost_open=True,
                    general_total_bound_closed=False)


def audit_word(vertices, arcs, word, root=0):
    actor = NativeRankRepair(vertices, arcs, root)
    actor.check()
    ledger = set()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor, ledger)
        check_queries(actor)
    return actor.report()


def static_case(vertices, arcs, root=0):
    tokens = tuple(range(len(arcs)))
    result = compile_certificate(vertices, arcs, tokens, root)
    check_certificate(vertices, arcs, tokens, root, result)
    return dict(result.work, n=len(vertices), m=len(arcs), certificate_tokens=len(result.tokens))


def hard_mate_word(t, eras, delayed=False):
    """NEW compiler's genuine selected-mate word, not inherited old rows."""
    tails, heads = tuple(range(3,t+3)), tuple(range(t+3,t+eras+3))
    vertices = tuple(range(t+eras+3+(t if delayed else 0)))
    arcs = [(0,1),(0,2)]+[(0,v) for v in heads]+[(1,v) for v in heads]
    arcs += [(1,u) for u in tails]
    if delayed:
        chain = tuple(range(t+eras+3,len(vertices)))
        arcs += [(2,chain[0])]+list(zip(chain,chain[1:]))
        arcs += [(chain[-1],u) for u in tails]
    else:
        arcs += [(v,u) for u in tails for v in heads]+[(2,u) for u in tails]
    arcs += [(u,w) for w in tails for u in tails if u!=w]
    arcs += [(u,v) for v in heads for u in tails]
    actor, ledger = NativeRankRepair(vertices,arcs,0), set()
    actor.check()
    old, word, era_queries = dict(actor.d), [], []
    for external in heads:
        v = actor.index[external]
        token = next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)
        before = actor.work["forest_replacements"]
        while True:
            assert token in actor.certificate
            actor.delete(token)
            actor.check()
            verify_charge(actor,ledger)
            check_queries(actor)
            assert actor.d == old
            word.append(token)
            live = {e for e in actor.incoming[v] if actor.active[e]
                    and actor.names[actor.arcs[e][0]-1] in tails}
            if len(live) <= 1:
                break
            choices = sorted(actor.certificate & live)
            assert len(choices) == 1
            token = choices[0]
        era_queries.append(actor.work["forest_replacements"]-before)
    assert len(word) == eras*t
    if delayed:
        assert actor.work["forest_replacements"] == 0
    return dict(actor.report(),t=t,eras=eras,delayed=delayed,word=word,
                era_full_queries=era_queries,actual_D_always_flat=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words", type=int, default=100)
    parser.add_argument("--seed", type=int, default=20261015)
    parser.add_argument("--exhaustive-four", action="store_true")
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_static_certificate_results.json")
    args = parser.parse_args()
    rng, static, dynamic = random.Random(args.seed), Counter(), Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3, 11)
        arcs = [(u,v) for u in range(n) for v in range(n) if rng.random()<.33]
        rng.shuffle(arcs)
        add_row(static, static_case(tuple(range(n)), arcs))
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(dynamic, audit_word(tuple(range(n)), arcs, word))
    seed = [(0,1),(0,2),(0,4),(1,3),(4,3),(2,3),(1,4),(3,4)]
    guards = dict(upstream=audit_word(tuple(range(5)),seed,[2]),
                  collapse=audit_word(tuple(range(5)),seed,[2,7,6]),
                  nonroot=audit_word(tuple(range(6)),[(0,1)]+[(u+1,v+1) for u,v in seed],[3]),
                  isolated_loop=audit_word(tuple(range(3)),[(0,1),(1,1)],[0,1]),
                  mixed=static_case(("root",0,"z",7),
                                    [("root",0),("root","z"),(0,7),("z",7),(7,0)],"root"),
                  parallel=static_case(tuple(range(4)),
                             [(0,1),(0,1),(0,2),(1,3),(2,3),(3,1),(3,3),(2,0)]))
    # Exact-rdom deep path without binary lifting or ancestor walks in
    # the producer. The deliberately expensive path checker is separate.
    n = 257
    guards["deep_highpaths"] = static_case(tuple(range(n)),
        list(zip(range(n-1),range(1,n)))+[(0,n-1)]
        +[(n-1,v) for v in range(1,n-1)]+[(v,v) for v in range(1,n,17)])
    result = dict(seed=args.seed, random_words=args.random_words, static=dict(static),
                  dynamic=dict(dynamic), focused_guards=guards, general_bound_closed=False)
    result["native_mate_words"] = [hard_mate_word(t,t,delayed)
                                   for t in (3,4,8,16) for delayed in (False,True)]
    if args.exhaustive_four:
        all_arcs = [(u,v) for u in range(4) for v in range(4) if u!=v]
        stotal,dtotal = Counter(),Counter()
        for mask in range(1 << len(all_arcs)):
            arcs = [e for i,e in enumerate(all_arcs) if mask >> i & 1]
            add_row(stotal, static_case(tuple(range(4)), arcs))
            for token in range(len(arcs)):
                add_row(dtotal, audit_word(tuple(range(4)), arcs, [token]))
        result["exhaustive_static_four"],result["exhaustive_dynamic_four"] = dict(stotal),dict(dtotal)
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(dict(status="PASS", static=result["static"], dynamic=result["dynamic"]),indent=2))


if __name__ == "__main__":
    main()
