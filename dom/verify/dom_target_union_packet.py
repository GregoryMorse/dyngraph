'''Complete fixed-target tight entry; GENERAL grounding-input R stays OPEN.

One common-endpoint path union per actual deletion, not one index per head.
Proof and independent O(mn log n) added bill: DOM_TARGET_RECHECK.md.
No current solve, checker answer, repeated callback star or record paths.
'''
from __future__ import annotations

from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_retained_offer import MembershipIndex
from dom_head_target_packet import HeadSettled


class TargetUnionPacketWave(SemanticLoopPacketWave):
    def delete(self,t):
        self.target_union=self.union_children=self.union_seen=None
        try:
            super().delete(t)
        finally:
            self.target_union=self.union_children=self.union_seen=None
        n,steps=len(self.vertices),self.work['deletions']
        assert self.work['target_union_seed_groups']<=n*steps
        assert self.work['target_union_tree_points']<=2*n*steps
        assert self.work['target_union_shadow_points']<=2*n*steps
        assert self.work['target_union_shadow_edges']<=2*n*steps
        assert self.work['target_union_callbacks']<=2*n*steps
        assert self.work['target_union_hits']<=steps

    def _prepare_retention(self,parent):
        super()._prepare_retention(parent)
        z=self.target
        if z not in parent or z%2:
            return
        adj={v:[] for v in parent}
        for v,p in parent.items():
            self.work['target_union_tree_points']+=1
            if p is not None:
                adj[v].append(p);adj[p].append(v)
        reroot={z:None};order=[z]
        for v in order:
            for q in adj[v]:
                self.work['target_union_reroot_edge_tests']+=1
                if q!=reroot[v]:
                    assert q not in reroot
                    reroot[q]=v;order.append(q)
        assert len(order)==len(parent)
        chosen={}
        g=self.group_first[z//2]
        while g is not None:
            self.work['target_union_seed_groups']+=1
            t=self._representative(g)
            u,b=self.arcs[t]
            assert b==z//2 and self.es.active[t]
            u=2*u+1
            if u in parent:
                old=chosen.get(u)
                if old is None or t<old[3][1]:
                    chosen[u]=(u,z,0,('arc',t,1))
            g=self.group_next[g]
        for v in reversed(order):
            if v==z or v not in chosen:
                continue
            p=reroot[v];record=chosen[v];old=chosen.get(p)
            self.work['target_union_propagations']+=1
            if old is None or record[3][1]<old[3][1]:
                chosen[p]=record
        self.target_union=chosen
        # Save exactly the baseline's valid retained child lists. Processing
        # them at callbacks visits each newly grounded point/edge only once.
        membership=MembershipIndex(parent,self.work)
        children={v:[] for v in parent}
        for v in parent:
            if v==0:
                continue
            self.work['target_union_descriptor_tests']+=1
            q=self.gparent[v]
            u,b,cost,tag=self.driver[v]
            valid=q in parent and u in parent and b==v
            valid=valid and (tag[0]!='arc' or self.es.active[tag[1]])
            valid=valid and self.gamma[q]+cost==self.gamma[v]
            if valid and membership.on_path(q,u,b):
                children[q].append(v)
        self.union_children=children;self.union_seen=set()

    def _after_ground_component(self,start,grounded):
        super()._after_ground_component(start,grounded)
        if self.union_children is None:
            return
        self.work['target_union_callbacks']+=1
        stack=[start]
        while stack:
            v=stack.pop()
            if v in self.union_seen:
                continue
            assert v in grounded
            self.union_seen.add(v)
            self.work['target_union_shadow_points']+=1
            driver=self.target_union.get(v)
            if driver is not None and self.gamma[v]==self.gamma[self.target]:
                assert v!=self.target and self.es.active[driver[3][1]]
                self.gparent[self.target],self.driver[self.target]=v,driver
                complete=set(grounded);complete.add(self.target)
                self.work['target_union_final_copy_points']+=len(complete)
                self.work['target_union_hits']+=1
                raise HeadSettled(complete)
            for c in self.union_children[v]:
                self.work['target_union_shadow_edges']+=1
                if self.gparent[c]==v and c not in self.union_seen:
                    stack.append(c)
