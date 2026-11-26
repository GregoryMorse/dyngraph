"""Native surviving-proof gate for rank-only failure-child queries.

NOT a general time closure: every missed proof gate still invokes a counted
LIVE static G-head solver. Initial failure facts are computed one head at
a time; only one fact per physical incoming-tail group is retained. No
current dominator truth, future deletion word, or checker feeds an answer.
"""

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
import re
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_failure_cursor import FailureCursorRepair, SlowFailureOracle
from dom_head_completion import add_row


class TreeIndex:
    """Linear-space immutable Euler/heavy-path index; no ancestor table."""
    def __init__(self,parent,root):
        self.parent,self.root = dict(parent),root
        children = {v:[] for v in parent}
        for v,p in parent.items():
            if p is not None:
                children[p].append(v)
        self.enter,self.exit,order = {},{},[]
        todo = [(root,False)]
        while todo:
            v,leave = todo.pop()
            if leave:
                self.exit[v] = len(order)
                continue
            self.enter[v] = len(order)
            order.append(v)
            todo.append((v,True))
            todo.extend((c,False) for c in reversed(children[v]))
        size,heavy = {},{}
        for v in reversed(order):
            size[v] = 1+sum(size[c] for c in children[v])
            heavy[v] = max(children[v],key=lambda c:size[c],default=None)
        self.chain,self.pos,self.order = {},{},[]
        todo = [(root,root)]
        while todo:
            v,top = todo.pop()
            self.chain[v],self.pos[v] = top,len(self.order)
            self.order.append(v)
            todo.extend((c,c) for c in children[v] if c!=heavy[v])
            if heavy[v] is not None:
                todo.append((heavy[v],top))

    def ancestor(self,a,b):
        return a in self.enter and b in self.enter and self.enter[a]<=self.enter[b]<self.exit[a]

    def child(self,h,u,work):
        if h==u or not self.ancestor(h,u):
            return None
        v = u
        while self.chain[v]!=self.chain[h]:
            work["cached_previous_tree_jumps"] += 1
            top = self.chain[v]
            if self.parent[top]==h:
                return top
            v = self.parent[top]
            assert v is not None
        return self.order[self.pos[h]+1]


class BrokenPaths:
    """Static tree paths: subtree range-add, root-path point query."""
    def __init__(self,index,work):
        self.index,self.work = index,work
        self.bit = [0]*(len(index.enter)+2)

    def _add(self,i,value):
        i += 1
        while i<len(self.bit):
            self.work["cached_path_update_nodes"] += 1
            self.bit[i] += value
            i += i & -i

    def cut(self,v):
        self._add(self.index.enter[v],1)
        self._add(self.index.exit[v],-1)

    def root_count(self,v):
        i,value = self.index.enter[v]+1,0
        while i:
            self.work["cached_path_query_nodes"] += 1
            value += self.bit[i]
            i -= i & -i
        return value

    def intact(self,h,u):
        assert self.index.ancestor(h,u)
        return self.root_count(u)==self.root_count(h)


class OutsidePath:
    """Static represented R tree, dynamic preferred paths, O(n) fields.

    access(v) exposes root..v. Aggregate min/max B-preorder values let a
    rightmost-outside search skip opaque subpaths. Splaying the result is
    essential to the standard amortized search/access bound.
    """
    def __init__(self,parent,value,work):
        self.parent,self.value,self.work = dict(parent),dict(value),work
        self.left,self.right = ({v:None for v in parent} for _ in range(2))
        self.minimum,self.maximum = dict(value),dict(value)

    def _auxroot(self,v):
        p = self.parent[v]
        return p is None or (self.left[p]!=v and self.right[p]!=v)

    def _pull(self,v):
        lo = hi = self.value[v]
        for c in (self.left[v],self.right[v]):
            if c is not None:
                lo,hi = min(lo,self.minimum[c]),max(hi,self.maximum[c])
        self.minimum[v],self.maximum[v] = lo,hi

    def _rotate(self,v):
        self.work["cached_splay_rotations"] += 1
        p,g = self.parent[v],self.parent[self.parent[v]]
        if not self._auxroot(p):
            if self.left[g]==p:
                self.left[g] = v
            else:
                assert self.right[g]==p
                self.right[g] = v
        self.parent[v] = g
        if self.left[p]==v:
            middle = self.right[v]
            self.left[p],self.right[v] = middle,p
        else:
            assert self.right[p]==v
            middle = self.left[v]
            self.right[p],self.left[v] = middle,p
        if middle is not None:
            self.parent[middle] = p
        self.parent[p] = v
        self._pull(p)
        self._pull(v)

    def _splay(self,v):
        while not self._auxroot(v):
            p = self.parent[v]
            if not self._auxroot(p):
                g = self.parent[p]
                same = (self.left[p]==v)==(self.left[g]==p)
                self._rotate(p if same else v)
            self._rotate(v)

    def _access(self,v):
        last,y = None,v
        while y is not None:
            self.work["cached_splay_access_steps"] += 1
            self._splay(y)
            above = self.parent[y]
            # Detached right children retain y as their represented-path
            # parent, rather than losing their represented-tree linkage.
            self.right[y] = last
            if last is not None:
                self.parent[last] = y
            self._pull(y)
            last,y = y,above
        self._splay(v)

    def outside(self,v,lo,hi):
        self._access(v)

        def contains(c):
            return c is not None and (self.minimum[c]<lo or self.maximum[c]>=hi)

        assert contains(v)
        y = v
        while True:
            self.work["cached_splay_search_steps"] += 1
            if contains(self.right[y]):
                y = self.right[y]
            elif not lo<=self.value[y]<hi:
                self._splay(y)
                return y
            else:
                assert contains(self.left[y])
                y = self.left[y]


class CausalInertGuard:
    """Sufficient all-failure-tree no-change tests, from original tokens.

    Three distinct direct-root tails into v survive any one vertex fault
    with two internally disjoint root-v paths. Losing direct-root status
    happens once per vertex; all outgoing group scans total at most m.
    """
    def __init__(self,a):
        self.a = a
        self.direct = {v:0 for v in a.vertices}
        self.spokes = {v:0 for v in a.vertices}
        self.out = {v:[] for v in a.vertices}
        for g,(u,v) in enumerate(a.group):
            a.work["causal_guard_initial_groups"] += 1
            self.out[u].append(g)
            if u==a.root and v!=a.root:
                self.direct[v] = a.count[g]
        for g,(u,v) in enumerate(a.group):
            a.work["causal_guard_initial_spoke_tests"] += 1
            if u!=a.root and u!=v and self.direct[u] and a.count[g]:
                self.spokes[v] += 1

    def delete(self,t):
        a = self.a
        u,v = a.arcs[t]
        g = a.token_group[t]
        remaining = a.count[g]-1
        a.work["causal_guard_queries"] += 1
        if not remaining and u!=a.root and u!=v and self.direct[u]:
            self.spokes[v] -= 1
            a.work["causal_guard_spoke_departures"] += 1
        if u==a.root and v!=a.root:
            self.direct[v] = remaining
            if not remaining:
                for other in self.out[v]:
                    a.work["causal_guard_outgoing_group_visits"] += 1
                    _,y = a.group[other]
                    if v!=y and a.count[other]:
                        self.spokes[y] -= 1
                        a.work["causal_guard_spoke_departures"] += 1
        assert self.spokes[v]>=0
        if u==v or v==a.root or remaining or a.es.level[u]==a.es.cap:
            a.work["causal_guard_trivial_proofs"] += 1
            return True
        if self.direct[v]:
            a.work["causal_guard_root_arc_proofs"] += 1
            return True
        if self.spokes[v]>=3:
            a.work["causal_guard_three_spoke_proofs"] += 1
            return True
        return False


    def check(self):
        # Independent inventory AFTER the producer fixes its answer.
        # No checker value is written into a maintained support field.
        a = self.a
        direct,spokes = ({v:0 for v in a.vertices} for _ in range(2))
        for g,(u,v) in enumerate(a.group):
            a.work["checker_guard_group_inspections"] += 1
            if u==a.root and v!=a.root:
                direct[v] = a.count[g]
        for g,(u,v) in enumerate(a.group):
            a.work["checker_guard_group_inspections"] += 1
            if u!=a.root and u!=v and direct[u] and a.count[g]:
                spokes[v] += 1
        assert direct==self.direct and spokes==self.spokes
        assert a.work["causal_guard_outgoing_group_visits"]<=len(a.group)
        assert a.work["causal_guard_spoke_departures"]<=len(a.group)
        a.work["checker_guard_inventory_calls"] += 1


class CachedFailureOracle(SlowFailureOracle):
    refresh_bank = False
    guard_enabled = False

    def __init__(self,owner,initial):
        super().__init__(owner)
        self.suppress_poll = False
        self.guard = CausalInertGuard(owner) if self.guard_enabled else None
        self.initializing = True
        self._install_bank(initial)
        self.previous = TreeIndex(owner.d,owner.root)
        self.deleted_head = None
        self.fact = [None]*len(owner.group)
        self.last_query = [None]*len(owner.group)
        # ONE temporary failure tree, discarded before the next head.
        # Initial O(n) solves are initialization, not hidden live work.
        live_work,initial_work = owner.work,Counter()
        owner.work = initial_work
        try:
            for x,h in owner.d.items():
                if x==owner.root:
                    continue
                needed = []
                for g in owner.groups[x]:
                    u,_ = owner.group[g]
                    initial_work["group_seeds"] += 1
                    if u not in owner.d or u==x or self.previous.ancestor(x,u):
                        owner.loops[g] = True
                        initial_work["absorbing_loops"] += 1
                    elif u==h:
                        self.fact[g] = h
                    else:
                        needed.append(g)
                if needed:
                    self._build(x)
                    for g in needed:
                        u,_ = owner.group[g]
                        q = super().child(x,h,u)
                        assert q is not None
                        self.fact[g] = q
        finally:
            owner.work = live_work
        for key,value in initial_work.items():
            key = key.removeprefix("failure_oracle_")
            live_work["cached_initial_"+key] += value
        self.initializing = False
        self.invalidate()

    def _install_bank(self,result):
        a = self.owner
        self.bank_d = TreeIndex(result.d,a.root)
        self.b = TreeIndex({a.root:None,**{v:a.arcs[t][0] for v,t in result.btoken.items()}},a.root)
        self.r = TreeIndex({a.root:None,**{v:a.arcs[t][0] for v,t in result.rtoken.items()}},a.root)
        self.bbroken,self.rbroken = BrokenPaths(self.b,a.work),BrokenPaths(self.r,a.work)
        self.outside = OutsidePath(self.r.parent,self.b.enter,a.work)
        self.bcuts = {t:v for v,t in result.btoken.items()}
        self.rcuts = {t:v for v,t in result.rtoken.items()}
        a.work["cached_bank_index_seeds"] += len(result.d)

    def after_build(self,result):
        if self.refresh_bank and not self.initializing:
            # Reuse the REAL native compiler's already-produced pair of
            # divergent trees as ONE shared bank, never per-head copies.
            self._install_bank(result)
            self.owner.work["cached_shared_bank_replacements"] += 1

    def before_delete(self,token):
        # This is the producer's exact PREVIOUS main D, never a current
        # truth solve. Its O(n) seed/index cost is explicitly counted.
        self.previous = TreeIndex(self.owner.d,self.owner.root)
        self.owner.work["cached_previous_tree_seeds"] += len(self.owner.d)
        self.deleted_head = self.owner.arcs[token][1]
        self.suppress_poll = bool(self.guard and self.guard.delete(token))
        if token in self.bcuts:
            self.bbroken.cut(self.bcuts[token])
            self.owner.work["cached_b_bank_losses"] += 1
        if token in self.rcuts:
            self.rbroken.cut(self.rcuts[token])
            self.owner.work["cached_r_bank_losses"] += 1

    def invalidate(self):
        if self.suppress_poll and self.tree is not None:
            # The proof covers ALL G-x dominator trees. Original bank
            # token losses still update their separate broken-path index.
            self.version = self.owner.version
        else:
            super().invalidate()

    def _group(self,x,u):
        a = self.owner
        gs,lo,hi = a.groups[x],0,len(a.groups[x])
        while lo<hi:
            a.work["cached_group_lookup_comparisons"] += 1
            mid = (lo+hi)//2
            if a.group[gs[mid]][0]<u:
                lo = mid+1
            else:
                hi = mid
        if lo<len(gs) and a.group[gs[lo]][0]==u:
            return gs[lo]
        return None

    def _nonloop(self,x,u):
        a = self.owner
        if self.previous.ancestor(x,u):
            return False
        if x==self.deleted_head:
            # G-x has literally not changed at this deletion.
            a.work["cached_same_head_nonloop_proofs"] += 1
            return True
        if a.es.level[u]<=a.es.level[x]:
            # The maintained shortest-tree path to u cannot visit x.
            a.work["cached_es_nonloop_proofs"] += 1
            return True
        if u not in self.b.enter or self.bank_d.ancestor(x,u):
            # A restricted refreshed bank may dominate u through x even
            # though the full current graph has an unrepresented escape.
            return None
        if not self.b.ancestor(x,u):
            intact = self.bbroken.root_count(u)==0
        else:
            w = self.outside.outside(u,self.b.enter[x],self.b.exit[x])
            intact = self.bbroken.root_count(w)==0 and self.rbroken.intact(w,u)
        if intact:
            a.work["cached_bank_nonloop_proofs"] += 1
            return True
        return None

    def _rankproof(self,x,h,p):
        a = self.owner
        if p is None or p==x:
            return False
        direct = self._group(p,h)
        if direct is not None and a.count[direct]:
            a.work["cached_direct_rank_proofs"] += 1
            return True
        if self.bank_d.parent.get(p)!=h:
            return False
        for index,broken in ((self.b,self.bbroken),(self.r,self.rbroken)):
            if not index.ancestor(h,p):
                return False
            if x!=h and index.ancestor(h,x) and index.ancestor(x,p):
                return False
            if not broken.intact(h,p):
                return False
        a.work["cached_bank_rank_proofs"] += 1
        return True

    def child(self,x,h,u):
        a = self.owner
        g = self._group(x,u)
        assert g is not None
        if self.head==x and self.version==a.version:
            a.work["cached_live_context_queries"] += 1
            q = super().child(x,h,u)
        else:
            a.work["failure_oracle_queries"] += 1
            nonloop = self._nonloop(x,u)
            if nonloop is False:
                a.work["cached_previous_loop_proofs"] += 1
                q = None
            else:
                fact = self.fact[g]
                p = self.previous.child(h,fact,a.work) if fact is not None else None
                if p is None:
                    p = self.previous.child(h,u,a.work)
                if nonloop and self._rankproof(x,h,p):
                    a.work["cached_fast_answers"] += 1
                    q = p
                else:
                    a.work["cached_fallback_nonloop" if not nonloop else "cached_fallback_rank"] += 1
                    # The full solve is LIVE, not a checker. Counter
                    # decrement avoids counting this one query twice.
                    a.work["failure_oracle_queries"] -= 1
                    q = super().child(x,h,u)
        if q is not None:
            self.fact[g] = q
        self.last_query[g] = a.version,h,q
        return q

    def check_after_head_answer(self,x):
        # Checker isolation: the head answer is already fixed. No checker
        # structure or value is copied into the producer's retained fields.
        from dominators import tarjan_doms
        a = self.owner
        graph = {v:[] for v in a.vertices if v!=x}
        for t,(u,v) in enumerate(a.arcs):
            if a.active[t] and u!=x and v!=x:
                graph[u].append(v)
        truth = dict(tarjan_doms(a.root,graph,use_ds=False).pred)
        index = TreeIndex(truth,a.root)
        for g in a.groups[x]:
            u,_ = a.group[g]
            query = self.last_query[g]
            if query is not None and query[0]==a.version:
                _,h,q = query
                expected = index.child(h,u,Counter()) if u in truth else None
                assert q==expected,("cached query",x,h,u,q,expected)
            q = self.fact[g]
            if q is not None and u in truth:
                assert index.ancestor(q,u),("cached fact",x,u,q)
        if self.head==x and self.version==a.version:
            assert self.tree==truth
        a.work["checker_cached_failure_calls"] += 1


class RefreshingFailureOracle(CachedFailureOracle):
    refresh_bank = True


class GuardedFailureOracle(RefreshingFailureOracle):
    guard_enabled = True


def audit_word(vertices,arcs,word,root=0,oracle_type=CachedFailureOracle):
    a = FailureCursorRepair(vertices,arcs,root,check_oracle=True,oracle_type=oracle_type)
    a.check()
    if a.oracle.guard is not None:
        a.oracle.guard.check()
    for token in word:
        a.delete(token)
        a.check()
        if a.oracle.guard is not None:
            a.oracle.guard.check()
            if a.oracle.suppress_poll and a.oracle.tree is not None:
                a.oracle.check_after_head_answer(a.oracle.head)
    row = a.report()
    row.update(native_surviving_proof_gate=True,initial_failure_solves=row.get("cached_initial_static_solves",0),
        live_failure_solves=row.get("failure_oracle_static_solves",0),
        live_slow_failure_oracle=row.get("failure_oracle_static_solves",0)>0,
        failure_oracle_time_bound_closed=False,general_total_bound_closed=False)
    return row


def dormant_dense(heads,oracle_type=CachedFailureOracle):
    vertices = tuple(range(heads+3))
    ends = tuple(range(3,heads+3))
    arcs = [(0,1),(0,2)]+[(u,v) for v in ends for u in (1,2)]
    start = len(arcs)
    arcs += [(u,v) for u in ends for v in ends if u!=v]
    row = audit_word(vertices,arcs,list(range(start,len(arcs))),oracle_type=oracle_type)
    assert row["true_parent_changes"]==0
    assert row.get("failure_oracle_static_solves",0)==0
    assert row.get("cached_fast_answers",0)>0
    return dict(row,heads=heads,slow_reference_solves=heads*heads*(heads-1))


def broken_bank_dense(heads,oracle_type):
    """Two historical-bank losses, then flat redundant-head deletions.

    Choosing the two entering-bank tokens uses the producer's INITIAL
    native certificate, not post-deletion truth or any future feed.
    """
    from dom_static_certificate import compile_certificate
    a,b = 5,6
    vertices = tuple(range(heads+7))
    ends = tuple(range(7,heads+7))
    arcs = [e for u in range(1,5) for e in ((0,u),(u,a))]+[(0,b)]
    arcs += [(u,v) for v in ends for u in (a,b)]
    start = len(arcs)
    arcs += [(u,v) for v in ends for u in ends if u!=v]
    initial = compile_certificate(vertices,arcs,tuple(range(len(arcs))),0)
    losses = sorted({initial.btoken[a],initial.rtoken[a]})
    assert len(losses)==2
    word = losses+list(range(start,len(arcs)))
    row = audit_word(vertices,arcs,word,oracle_type=oracle_type)
    assert row["true_parent_changes"]==0
    assert row.get("cursor_source_advances",0)==0
    if not oracle_type.refresh_bank:
        calls = heads*(heads*(heads-1)+2)
        assert row.get("failure_oracle_static_solves",0)==calls
        assert row.get("failure_oracle_original_input_visits",0)==len(arcs)*calls
    else:
        assert row.get("failure_oracle_static_solves",0)<=2
    return dict(row,heads=heads,bank_loss_tokens=losses)


def rotating_bank_dense(heads,oracle_type,private_depth=1):
    """Private a_i -> x_i channels; every x_i also has incoming p.

    The p bank needs two x_i channels. A demanded failure head can strike
    that bank even when NO original bank arc is being deleted. Dense
    redundant a_i -> a_j deletions supply the flat legal word.
    """
    assert heads>=4 and private_depth in (1,3)
    hub = 2*heads+1
    tails = tuple(range(1,heads+1))
    ends = tuple(range(heads+1,2*heads+1))
    if private_depth==1:
        vertices = tuple(range(hub+1))
        arcs = [(0,u) for u in tails]
    else:
        arcs,next_vertex = [],hub+1
        for u in tails:
            for _ in range(3):
                b,c = next_vertex,next_vertex+1
                next_vertex += 2
                arcs += [(0,b),(b,c),(c,u)]
        vertices = tuple(range(next_vertex))
    arcs += list(zip(tails,ends))
    arcs += [(v,hub) for v in ends]+[(hub,v) for v in ends]
    start = len(arcs)
    arcs += [(u,v) for v in tails for u in tails if u!=v]
    from dom_static_certificate import compile_certificate
    initial = compile_certificate(vertices,arcs,tuple(range(len(arcs))),0)
    first = initial.btoken[hub]
    assert arcs[first][1]==hub
    word = [first]+list(range(start,len(arcs)))
    row = audit_word(vertices,arcs,word,oracle_type=oracle_type)
    formula_n = (2 if private_depth==1 else 8)*heads+2
    formula_m = heads*heads+(3 if private_depth==1 else 11)*heads
    assert len(vertices)==formula_n and len(arcs)==formula_m
    assert row.get("true_parent_changes",0)==0
    assert row.get("cursor_source_advances",0)==0
    assert row.get("es_level_increase",0)==0
    refuted = not oracle_type.guard_enabled or private_depth==3
    if refuted:
        assert row.get("failure_oracle_static_solves",0)>=len(word)
    else:
        assert row.get("causal_failure_guard_skips",0)==heads*(heads-1)
        assert row.get("failure_oracle_static_solves",0)<=heads+1
    assert row.get("failure_oracle_original_input_visits",0)==len(arcs)*row["failure_oracle_static_solves"]
    return dict(row,heads=heads,private_depth=private_depth,word_length=len(word),bank_loss_token=first,
        formula_n=formula_n,formula_m=formula_m,
        lower_bound_live_solves=len(word) if refuted else 0,single_bank_time_bound_refuted=refuted,
        general_conjecture_refuted=False)


def path_index_audit(seed):
    rng,work = random.Random(seed),Counter()
    queries = 0
    for n in (2,3,8,31,100):
        parent = {1:None,**{v:rng.randrange(1,v) for v in range(2,n+1)}}
        values = list(range(n))
        rng.shuffle(values)
        value = dict(zip(parent,values))
        index = OutsidePath(parent,value,work)
        for _ in range(10*n):
            v = rng.randrange(1,n+1)
            lo = rng.randrange(n)
            hi = rng.randrange(lo+1,n+1)
            expected = v
            while expected is not None and lo<=value[expected]<hi:
                expected = parent[expected]
            if expected is not None:
                assert index.outside(v,lo,hi)==expected
                queries += 1
    return dict(work,queries=queries)


def verify_artifacts():
    """Mechanical checks only; these do NOT certify mathematical proofs."""
    core = (ROOT / "dom_paper/dynamicdominators_research_core.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}",core)
    refs = re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",core)
    assert len(labels)==len(set(labels)),"duplicate core label"
    assert set(refs)<=set(labels),"undefined core reference"
    stack = []
    events = re.findall(r"\\(begin|end)\{([^}]+)\}",core)
    for kind,env in events:
        if kind=="begin":
            stack.append(env)
        else:
            assert stack and stack.pop()==env,"mismatched TeX environment"
    assert not stack
    assert all(line==line.rstrip(" \t") for line in core.splitlines())
    cites = {key.strip() for group in re.findall(r"\\cite\{([^}]+)\}",core) for key in group.split(",")}
    bib = (ROOT / "dom_paper/biblio-dom.bib").read_text(encoding="utf-8")
    assert cites<=set(re.findall(r"@\w+\{([^,]+),",bib))
    for name in ("dom_cached_failure_results.json","dom_cached_failure_refresh_results.json","dom_cached_failure_guard_results.json"):
        data = json.loads((ROOT/'dom'/name).read_text(encoding="utf-8"))
        assert data["general_bound_closed"] is False
        assert data["exhaustive_four"]["original_deletions"]==24576
        for row in data["deep_rotating_bank_dense"]:
            assert row["live_failure_solves"]>=row["word_length"]
            assert row["general_conjecture_refuted"] is False
        if data["causal_guard"]:
            assert data["random"]["checker_guard_inventory_calls"]==data["random_words"]+data["random"]["original_deletions"]
            for row in data["rotating_bank_dense"]:
                assert row["causal_failure_guard_skips"]==row["heads"]*(row["heads"]-1)
    slow = json.loads((ROOT / "dom/dom_failure_cursor_results.json").read_text(encoding="utf-8"))["random"]
    keys = ("original_deletions","failure_oracle_queries","failure_oracle_static_solves","cursor_new_member_visits","cursor_source_advances")
    assert tuple(slow[k] for k in keys)==(1625,1774,790,837,240)
    digest = hashlib.sha256((ROOT / "dom/dom_static_certificate_results.json").read_bytes()).hexdigest()
    assert digest=="f7349660a18dcb33517b6e5fbf10519c903fb9dff896ef16c7e5c59c3c5ef4bc"
    print(json.dumps(dict(status="PASS",core_labels=len(labels),environment_events=len(events),
        citations=len(cites),three_native_suites=True,legacy_counters_preserved=True,
        static_manifest_preserved=True,proofs_mechanically_certified=False,general_bound_closed=False),indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words",type=int,default=100)
    parser.add_argument("--seed",type=int,default=20261031)
    parser.add_argument("--exhaustive-four",action="store_true")
    parser.add_argument("--refresh-bank",action="store_true")
    parser.add_argument("--causal-guard",action="store_true")
    parser.add_argument("--check-artifacts",action="store_true")
    parser.add_argument("--output",type=Path,default=ROOT / "dom/dom_cached_failure_results.json")
    args = parser.parse_args()
    if args.check_artifacts:
        verify_artifacts()
        return
    oracle_type = GuardedFailureOracle if args.causal_guard else RefreshingFailureOracle if args.refresh_bank else CachedFailureOracle
    rng,totals = random.Random(args.seed),Counter()
    for _ in range(args.random_words):
        n = rng.randrange(3,11)
        arcs = [(u,v) for u in range(n) for v in range(n) if rng.random()<.33]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        add_row(totals,audit_word(tuple(range(n)),arcs,word,oracle_type=oracle_type))
    cases = dict(rising_optimum=(tuple(range(4)),[(0,1),(1,2),(0,3),(1,3),(2,3)],[3],0),
        partial_anchor_death=(tuple(range(6)),[(0,1),(0,1),(1,2),(1,3),(0,4),(2,5),(3,5),(4,5)],[0,2,1],0),
        class_merge=(tuple(range(4)),[(0,1),(0,1),(0,2),(1,2),(1,3),(2,3)],[0,2],0),
        nested_cut=(tuple(range(6)),[(0,1),(1,2),(2,3),(1,4),(3,4),(3,5),(4,5),(5,4)],[3],0),
        parallel=(tuple(range(4)),[(0,1),(0,1),(0,2),(1,3),(2,3),(3,1),(3,3)],[0,1,4,6,2,3,5],0),
        nonzero_root=(("v",0,"root",("tail",2)),[("root",0),("root","v"),(0,("tail",2)),("v",("tail",2)),(("tail",2),0)],[0,1,4,2,3],"root"))
    result = dict(seed=args.seed,random_words=args.random_words,random=dict(totals),
        refresh_bank=oracle_type.refresh_bank,causal_guard=args.causal_guard,
        guards={name:audit_word(*case[:3],root=case[3],oracle_type=oracle_type) for name,case in cases.items()},
        dormant_dense=[dormant_dense(h,oracle_type) for h in (3,4,6,8,12)],
        broken_bank_dense=[broken_bank_dense(h,oracle_type) for h in (3,4,6,8,12)],
        rotating_bank_dense=[rotating_bank_dense(h,oracle_type) for h in (4,6,8,12)],
        deep_rotating_bank_dense=[rotating_bank_dense(h,oracle_type,3) for h in (4,6,8,12)],
        path_index=path_index_audit(args.seed),general_bound_closed=False)
    if args.exhaustive_four:
        total = Counter()
        choices = [(u,v) for u in range(4) for v in range(4) if u!=v]
        for mask in range(1<<len(choices)):
            arcs = [e for i,e in enumerate(choices) if mask>>i&1]
            for token in range(len(arcs)):
                add_row(total,audit_word(tuple(range(4)),arcs,[token],oracle_type=oracle_type))
        result["exhaustive_four"] = dict(total)
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    print(json.dumps(dict(status="PASS",random_words=args.random_words,
        deletions=totals["original_deletions"],queries=totals["failure_oracle_queries"],
        native_fast_answers=totals["cached_fast_answers"],live_failure_solves=totals["failure_oracle_static_solves"],
        refresh_bank=oracle_type.refresh_bank,causal_guard=args.causal_guard,
        exhaustive_deletions=result.get("exhaustive_four",{}).get("original_deletions",0),
        broken_bank_solves=[r["live_failure_solves"] for r in result["broken_bank_dense"]],
        rotating_bank_solves=[r["live_failure_solves"] for r in result["rotating_bank_dense"]],
        deep_rotating_bank_solves=[r["live_failure_solves"] for r in result["deep_rotating_bank_dense"]],
        general_bound_closed=False),indent=2))


if __name__=="__main__":
    main()
