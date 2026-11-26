"""Rank-only logical-anchor cursor; its failure-dominator oracle is SLOW.

This is a new consumer reduction, not an implementation of the missing
fast oracle and not a closure claim. A one-head-at-a-time static G-x solve
is charged as LIVE producer work, never relabeled as a checker or wave.
No minimum-pair length, future deletion, or optimum-matroid role is used.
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
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_head_completion import RootES, add_row
from dom_static_certificate import compile_certificate


class SlowFailureOracle:
    """ONE live G-head dominator tree, discarded when the head changes."""
    def __init__(self,owner,initial=None):
        self.owner = owner
        self.head = self.version = None
        self.tree = self.chain = self.pos = self.order = None

    def invalidate(self):
        self.head = self.version = None
        self.tree = self.chain = self.pos = self.order = None

    def _build(self,x):
        a = self.owner
        tokens = []
        for t,(u,v) in enumerate(a.arcs):
            a.work["failure_oracle_original_input_visits"] += 1
            if a.active[t] and u!=x and v!=x:
                tokens.append(t)
        vertices = tuple(v for v in a.vertices if v!=x)
        a.work["failure_oracle_vertex_input_visits"] += len(a.vertices)
        result = compile_certificate(vertices,a.arcs,tokens,a.root)
        a.work["failure_oracle_static_solves"] += 1
        for key,value in result.work.items():
            a.work["failure_oracle_compiler_"+key] += value
        self.tree = result.d
        kids = {v:[] for v in self.tree}
        for v,p in self.tree.items():
            if p is not None:
                kids[p].append(v)
        order,todo = [],[a.root]
        while todo:
            v = todo.pop()
            order.append(v)
            todo.extend(kids[v])
        size,heavy = {},{}
        for v in reversed(order):
            size[v] = 1+sum(size[c] for c in kids[v])
            heavy[v] = max(kids[v],key=lambda c:size[c],default=None)
        self.chain,self.pos,self.order = {},{},[]
        todo = [(a.root,a.root)]
        while todo:
            v,top = todo.pop()
            self.chain[v],self.pos[v] = top,len(self.order)
            self.order.append(v)
            todo.extend((c,c) for c in kids[v] if c!=heavy[v])
            if heavy[v] is not None:
                todo.append((heavy[v],top))
        self.head,self.version = x,a.version
        a.work["failure_oracle_tree_index_vertices"] += len(self.tree)
        completed = getattr(self,"after_build",None)
        if completed is not None:
            completed(result)

    def child(self,x,h,u):
        a = self.owner
        a.work["failure_oracle_queries"] += 1
        assert x!=a.root and u!=h and h!=x
        if self.head!=x or self.version!=a.version:
            self._build(x)
        if u not in self.tree:
            return None
        # h dominates every live incoming tail in G-x. Heavy paths
        # return its first child without an O(n log n) ancestor table.
        v = u
        while self.chain[v]!=self.chain[h]:
            a.work["failure_oracle_index_jumps"] += 1
            top = self.chain[v]
            if self.tree[top]==h:
                return top
            v = self.tree[top]
            assert v is not None,"source premise violated"
        assert self.pos[v]>self.pos[h],"source must be a proper ancestor"
        return self.order[self.pos[h]+1]

    def check_after_head_answer(self,x):
        if self.head!=x or self.version!=self.owner.version:
            return
        a = self.owner
        from dominators import tarjan_doms
        graph = {v:[] for v in a.vertices if v!=x}
        for t,(u,v) in enumerate(a.arcs):
            if a.active[t] and u!=x and v!=x:
                graph[u].append(v)
        assert self.tree==dict(tarjan_doms(a.root,graph,use_ds=False).pred)
        a.work["checker_failure_oracle_calls"] += 1


class CursorState:
    def __init__(self):
        self.next = self.first = 0
        self.anchor = []
        self.mate = self.direct = None


class FailureCursorRepair:
    def __init__(self,vertices,arcs,root,check_oracle=False,oracle_type=SlowFailureOracle):
        self.names = tuple(vertices)
        self.index = {v:i+1 for i,v in enumerate(vertices)}
        if len(self.index)!=len(vertices):
            raise ValueError("duplicate vertex")
        self.vertices = tuple(range(1,len(vertices)+1))
        self.root = self.index[root]
        self.arcs = tuple((self.index[u],self.index[v]) for u,v in arcs)
        self.active = [True]*len(arcs)
        self.work,self.version = Counter(),0
        self.incoming,self.outgoing = ({v:[] for v in self.vertices} for _ in range(2))
        rows = {v:{} for v in self.vertices}
        self.group,self.count,self.token_group = [],[],[]
        for t,(u,v) in enumerate(self.arcs):
            self.incoming[v].append(t)
            self.outgoing[u].append(t)
            if u not in rows[v]:
                rows[v][u] = len(self.group)
                self.group.append((u,v))
                self.count.append(0)
            g = rows[v][u]
            self.count[g] += 1
            self.token_group.append(g)
        self.groups = {v:tuple(rows[v][u] for u in sorted(rows[v])) for v in self.vertices}
        self.loops = [False]*len(self.group)
        self.es = RootES(self.vertices,self.arcs,self.active,self.incoming,self.outgoing,self.root,self.work)
        result = compile_certificate(self.vertices,self.arcs,tuple(range(len(arcs))),self.root)
        self.d,self.source = dict(result.d),dict(result.d)
        self.initial_certificate,self.certificate_intact = set(result.tokens),True
        self.work["initial_native_compiler_calls"] += 1
        for key,value in result.work.items():
            self.work["initial_native_compiler_"+key] += value
        self.state,self.epochs = {},Counter()
        self.oracle = oracle_type(self,result)
        self.check_oracle = check_oracle
        for v in self.d:
            if v!=self.root:
                self._reset(v)

    def _reset(self,x):
        h = self.source[x]
        self.epochs[x] += 1
        assert self.epochs[x]<=len(self.vertices)
        self.work["cursor_source_epochs"] += 1
        self.work["cursor_epoch_group_budget"] += len(self.groups[x])
        s = CursorState()
        self.state[x] = s
        # Sorted head-local tails: one binary search per source change,
        # then O(1) active-count reads at deletion-time head polls.
        gs,lo,hi = self.groups[x],0,len(self.groups[x])
        while lo<hi:
            self.work["cursor_direct_lookup_comparisons"] += 1
            mid = (lo+hi)//2
            if self.group[gs[mid]][0]<h:
                lo = mid+1
            else:
                hi = mid
        if lo<len(gs) and self.group[gs[lo]][0]==h:
            s.direct = gs[lo]

    def _key(self,g):
        u,x = self.group[g]
        if self.loops[g]:
            self.work["cursor_cached_loop_tests"] += 1
            return None
        if self.count[g]==0 or u==x or self.es.level[u]==self.es.cap:
            self.loops[g] = True
            self.work["cursor_permanent_loops"] += 1
            return None
        assert u!=self.source[x],"a live direct source arc short-circuits the cursor"
        q = self.oracle.child(x,self.source[x],u)
        if q is None:
            self.loops[g] = True
            self.work["cursor_permanent_loops"] += 1
        return q

    def _next(self,x):
        s = self.state[x]
        while s.next<len(self.groups[x]):
            g = self.groups[x][s.next]
            s.next += 1
            self.work["cursor_new_member_visits"] += 1
            q = self._key(g)
            if q is not None:
                return g,q
        return None,None

    def _settle(self,x):
        self.work["cursor_head_polls"] += 1
        while True:
            s,h = self.state[x],self.source[x]
            if s.direct is not None and self.count[s.direct]:
                self.work["cursor_direct_answers"] += 1
                return h
            while True:
                aq = None
                while s.first<len(s.anchor):
                    self.work["cursor_known_member_tests"] += 1
                    aq = self._key(s.anchor[s.first])
                    if aq is not None:
                        break
                    s.first += 1
                    self.work["cursor_known_member_retirements"] += 1
                if aq is None:
                    g = s.mate
                    s.mate = None
                    aq = self._key(g) if g is not None else None
                    if aq is not None:
                        self.work["cursor_anchor_promotions"] += 1
                    else:
                        g,aq = self._next(x)
                    assert aq is not None,"reachable head has a nonloop incoming tail"
                    s.anchor,s.first = [g],0
                if s.mate is None:
                    g,mq = self._next(x)
                    s.mate = g
                else:
                    mq = self._key(s.mate)
                    if mq is None:
                        s.mate = None
                        self.work["cursor_mate_retirements"] += 1
                        continue
                if s.mate is None:
                    # Every nonloop examined so far is parallel to the
                    # logical anchor. q is a NEW true dominator of x.
                    assert aq!=h and aq!=x
                    self.source[x] = aq
                    self.work["cursor_source_advances"] += 1
                    self._reset(x)
                    break
                if mq==aq:
                    s.anchor.append(s.mate)
                    s.mate = None
                    self.work["cursor_class_absorptions"] += 1
                    continue
                return h

    def delete(self,token):
        if not isinstance(token,int) or not 0<=token<len(self.arcs) or not self.active[token]:
            raise ValueError("invalid original token")
        before = getattr(self.oracle,"before_delete",None)
        if before is not None:
            before(token)
        self.version += 1
        self.work["original_deletions"] += 1
        self.count[self.token_group[token]] -= 1
        self.es.delete(token)
        self.oracle.invalidate()
        if getattr(self.oracle,"suppress_poll",False):
            if token in self.initial_certificate:
                self.certificate_intact = False
            self.work["causal_failure_guard_skips"] += 1
            assert set(self.d)==self.es.reachable()
            self._budgets()
            return
        if self.certificate_intact and token not in self.initial_certificate:
            self.work["certificate_guard_skips"] += 1
            assert set(self.d)==self.es.reachable()
            self._budgets()
            return
        # An intact old certificate is a sufficient miss guard. No new
        # certificate is claimed after its first loss; the slow oracle
        # then remains explicitly on the producer bill.
        self.certificate_intact = False
        current = {self.root:None}
        for x in self.vertices:
            if x==self.root or self.es.level[x]==self.es.cap:
                continue
            current[x] = self._settle(x)
            if self.check_oracle:
                self.oracle.check_after_head_answer(x)
        self.work["true_parent_changes"] += sum(current[v]!=self.d[v] for v in current if v!=self.root)
        self.d = current
        self._budgets()

    def _budgets(self):
        n,m = len(self.vertices),len(self.arcs)
        w = self.work
        assert w["cursor_epoch_group_budget"]<=n*len(self.group)
        assert w["cursor_new_member_visits"]<=w["cursor_epoch_group_budget"]
        assert w["cursor_class_absorptions"]<=w["cursor_new_member_visits"]
        assert w["cursor_known_member_retirements"]<=w["cursor_new_member_visits"]
        assert w["cursor_permanent_loops"]<=len(self.group)
        assert w["cursor_source_advances"]<=n*max(0,n-1)
        # Every query follows a poll/advance, a new point, an absorption,
        # or a one-shot known-point retirement. No label-rise reset.
        budget = w["cursor_head_polls"]+w["cursor_source_advances"]+w["cursor_new_member_visits"]
        assert w["failure_oracle_queries"]<=8*budget
        assert w["failure_oracle_static_solves"]<=n*w["original_deletions"]
        assert sum(len(s.anchor) for s in self.state.values())<=len(self.group)
        assert w["cursor_head_polls"]<=n*m

    def check(self):
        from dominators import tarjan_doms
        graph = {v:[] for v in self.vertices}
        for t,(u,v) in enumerate(self.arcs):
            if self.active[t]:
                graph[u].append(v)
        assert self.d==dict(tarjan_doms(self.root,graph,use_ds=False).pred)
        self.work["checker_main_calls"] += 1
        self._budgets()

    def report(self):
        return dict(self.work,n=len(self.vertices),m=len(self.arcs),groups=len(self.group),
            cursor_live_member_slots=sum(len(s.anchor) for s in self.state.values()),
            oracle_retained_trees=int(self.oracle.tree is not None),
            query_volume_bound_closed=True,consumer_space_bound_closed=True,
            live_slow_failure_oracle=True,failure_oracle_time_bound_closed=False,
            general_total_bound_closed=False)


def audit_word(vertices,arcs,word,root=0):
    a = FailureCursorRepair(vertices,arcs,root,check_oracle=True)
    a.check()
    for token in word:
        a.delete(token)
        a.check()
    return a.report()


def dormant_dense(heads):
    """The SLOW oracle has nm^2 work even at completely flat truth."""
    vertices = tuple(range(heads+3))
    ends = tuple(range(3,heads+3))
    arcs = [(0,1),(0,2)]+[(u,v) for v in ends for u in (1,2)]
    start = len(arcs)
    arcs += [(u,v) for u in ends for v in ends if u!=v]
    row = audit_word(vertices,arcs,list(range(start,len(arcs))))
    calls = heads*heads*(heads-1)
    assert row["true_parent_changes"]==0
    assert row["failure_oracle_static_solves"]==calls
    assert row["failure_oracle_original_input_visits"]==calls*len(arcs)
    assert row.get("cursor_source_advances",0)==0
    assert row.get("certificate_guard_skips",0)==0
    return dict(row,heads=heads,formula_failure_solves=calls,
        slow_oracle_bound_refuted=True,general_conjecture_refuted=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words",type=int,default=100)
    parser.add_argument("--seed",type=int,default=20261018)
    parser.add_argument("--exhaustive-four",action="store_true")
    parser.add_argument("--output",type=Path,default=ROOT / "dom/dom_failure_cursor_results.json")
    args = parser.parse_args()
    rng,totals = random.Random(args.seed),Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3,11)
        arcs = [(u,v) for u in range(n) for v in range(n) if rng.random()<.33]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(totals,audit_word(tuple(range(n)),arcs,word))
    # The archived risingloop counterexample is harmless to semantic rank;
    # the direct source arc makes its idom answer immediate, independent
    # of which last arc attains the shortest pair.
    cases = dict(rising_optimum=(tuple(range(4)),[(0,1),(1,2),(0,3),(1,3),(2,3)],[3],0),
        dead_representative=(tuple(range(5)),[(0,1),(1,2),(1,3),(2,4),(3,4)],[1,0],0),
        partial_anchor_death=(tuple(range(6)),[(0,1),(0,1),(1,2),(1,3),(0,4),(2,5),(3,5),(4,5)],[0,2,1],0),
        class_merge=(tuple(range(4)),[(0,1),(0,1),(0,2),(1,2),(1,3),(2,3)],[0,2],0),
        nested_cut=(tuple(range(6)),[(0,1),(1,2),(2,3),(1,4),(3,4),(3,5),(4,5),(5,4)],[3],0),
        parallel=(tuple(range(4)),[(0,1),(0,1),(0,2),(1,3),(2,3),(3,1),(3,3)],[0,1,4,6,2,3,5],0),
        nonzero_root=(("v",0,"root",("tail",2)),[("root",0),("root","v"),(0,("tail",2)),("v",("tail",2)),(("tail",2),0)],[0,1,4,2,3],"root"))
    guards = {name:audit_word(*case[:3],root=case[3]) for name,case in cases.items()}
    assert guards["partial_anchor_death"]["cursor_class_absorptions"]>=1
    assert guards["partial_anchor_death"]["cursor_known_member_retirements"]>=2
    assert guards["partial_anchor_death"]["cursor_anchor_promotions"]>=1
    assert guards["class_merge"]["cursor_class_absorptions"]>=1
    result = dict(seed=args.seed,random_words=args.random_words,random=dict(totals),guards=guards,
        query_volume_bound_closed=True,failure_oracle_time_bound_closed=False,general_bound_closed=False)
    result["dormant_dense"] = [dormant_dense(h) for h in (3,4,6,8,12)]
    if args.exhaustive_four:
        choices = [(u,v) for u in range(4) for v in range(4) if u!=v]
        total = Counter()
        for mask in range(1<<len(choices)):
            arcs = [e for i,e in enumerate(choices) if mask>>i&1]
            for token in range(len(arcs)):
                add_row(total,audit_word(tuple(range(4)),arcs,[token]))
        result["exhaustive_four"] = dict(total)
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(dict(status="PASS",random=dict(totals),general_bound_closed=False),indent=2))


if __name__=="__main__":
    main()
