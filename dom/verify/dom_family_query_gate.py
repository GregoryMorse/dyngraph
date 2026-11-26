'''Native tightness-only query gate; the GENERAL residual bound stays OPEN.

Old dominator regions are convex in every surviving rooted input TREE.
Contract each old family once. Marked-vertex tree cuts then decide tight
path existence in O(1); recover the original tie only on a successful
query, at most O(n) times per update. Discovery/stars are NOT omitted.
The prototype binds a backend temporarily, preserving frozen source files.
'''
from __future__ import annotations

from collections import Counter,deque
import math
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_cached_failure import TreeIndex
import dom_retained_offer as retained
from dom_target_union_packet import TargetUnionPacketWave

OriginalMinimum=retained.GroundedPathMinimum


class CutMarkerForest:
    '''Fixed forest, insert-only markers, constant-time any-marker queries.

    Cuts enumerate all but a largest-weight surviving part in lockstep,
    one adjacency inspection per task. Original degree+2 is the fixed
    vertex weight; relabeling is charged by weighted halving, not size.
    '''
    def __init__(self,parent,work):
        self.parent=dict(parent);self.work=work
        self.adj={v:[] for v in parent};self.marked=set()
        for v,p in parent.items():
            if p is not None:
                self.adj[v].append(p);self.adj[p].append(v)
        self.depth={};self.owner={};self.meta={};self.next_id=0
        for root,p in parent.items():
            if p is not None:
                continue
            cid=self.next_id;self.next_id+=1;todo=[root];mass=0
            self.depth[root]=0
            for v in todo:
                self.owner[v]=cid;mass+=len(self.adj[v])+2
                for w in self.adj[v]:
                    if w!=parent[v]:
                        assert parent[w]==v
                        self.depth[w]=self.depth[v]+1;todo.append(w)
            self.meta[cid]=(root,mass)
        assert len(self.owner)==len(parent)
        self.initial_mass=sum(len(ns)+2 for ns in self.adj.values())
        self.relabel_mass=self.walk_steps=self.cuts=0
        work['gate_forest_vertices']+=len(parent)
        work['gate_forest_initial_mass']+=self.initial_mass

    def _walk(self,start,cid,nodes):
        # Each visited vertex performs precisely original-degree+2 tasks.
        stack=[[start,None,-1]]
        while stack:
            v,p,j=stack[-1]
            if j==-1:
                nodes.append(v);stack[-1][2]=0
                self.walk_steps+=1;yield None
            elif j<len(self.adj[v]):
                w=self.adj[v][j];stack[-1][2]+=1
                self.walk_steps+=1;yield None
                if w!=p and w not in self.marked and self.owner[w]==cid:
                    stack.append([w,v,-1])
            else:
                stack.pop();self.walk_steps+=1;yield None

    def mark(self,v):
        assert v in self.parent and v not in self.marked
        self.cuts+=1;self.marked.add(v)
        cid=self.owner[v];oldtop,oldmass=self.meta[cid]
        self.owner[v]=None
        neighbors=[]
        for w in self.adj[v]:
            self.work['gate_cut_adjacency_tests']+=1
            if w not in self.marked:
                assert self.owner[w]==cid
                neighbors.append(w)
        remaining=oldmass-len(self.adj[v])-2
        if not neighbors:
            assert remaining==0;del self.meta[cid];return
        def top(start):
            return oldtop if start==self.parent[v] else start
        if len(neighbors)==1:
            self.meta[cid]=(top(neighbors[0]),remaining);return
        active=deque()
        for w in neighbors:
            nodes=[];active.append((w,self._walk(w,cid,nodes),nodes))
        smaller=[]
        while len(active)>1:
            item=active.popleft()
            try:
                next(item[1]);active.append(item)
            except StopIteration:
                smaller.append(item)
                self.work['gate_completed_walks']+=1
        keep=active[0][0]
        for start,walk,nodes in smaller:
            mass=sum(len(self.adj[w])+2 for w in nodes)
            self.work['gate_relabel_mass_tests']+=len(nodes)
            new=self.next_id;self.next_id+=1
            for w in nodes:
                assert self.owner[w]==cid
                self.owner[w]=new;self.work['gate_relabel_vertices']+=1
            self.meta[new]=(top(start),mass)
            self.relabel_mass+=mass;remaining-=mass
        assert remaining>0
        assert all(self.meta[self.owner[item[2][0]]][1]<=remaining+1
            for item in smaller)
        self.meta[cid]=(top(keep),remaining)

    def query(self,u,v):
        self.work['gate_component_queries']+=1
        if u in self.marked:
            return u
        if v in self.marked:
            return v
        a,b=self.owner[u],self.owner[v]
        if a==b:
            return None
        ra,rb=self.meta[a][0],self.meta[b][0]
        r=ra if self.depth[ra]>=self.depth[rb] else rb
        q=self.parent[r]
        assert q in self.marked
        return q

    def close_account(self):
        N=len(self.parent)
        assert self.walk_steps<=2*self.relabel_mass+N
        bound=self.initial_mass*max(1,math.ceil(math.log2(max(2,self.initial_mass))))
        assert self.relabel_mass<=bound
        self.work['gate_walk_tasks']+=self.walk_steps
        self.work['gate_weight_relabels']+=self.relabel_mass
        self.work['gate_weight_relabel_bound']+=bound


class FamilyAnchors:
    '''O(G+n) cache; refresh only endpoints with a NEW dominator or death.'''
    def __init__(self,actor):
        self.actor=actor;self.work=actor.work
        self.previous=dict(actor.d);self.index=TreeIndex(self.previous,actor.root)
        self.ins={v:[] for v in actor.vertices}
        self.out={v:[] for v in actor.vertices}
        self.cache=[None]*len(actor.members);self.stamp=[-1]*len(actor.members)
        self.epoch=0;self.changed_counts=Counter()
        for g,ts in enumerate(actor.members):
            u,b=actor.arcs[ts[0]]
            self.ins[b].append(g);self.out[u].append(g)
            self._set(g)
        self.work['gate_anchor_initial_groups']+=len(actor.members)

    def child(self,h,u):
        self.work['gate_anchor_queries']+=1
        if h==u:
            return None
        assert self.index.ancestor(h,u)
        v=u
        while self.index.chain[v]!=self.index.chain[h]:
            self.work['gate_anchor_light_jumps']+=1
            top=self.index.chain[v]
            if self.index.parent[top]==h:
                return top
            v=self.index.parent[top]
            assert v is not None
        return self.index.order[self.index.pos[h]+1]

    def _set(self,g):
        self.work['gate_anchor_group_writes']+=1
        u,b=self.actor.arcs[self.actor.members[g][0]]
        if self.actor.group_count[g]==0 or u not in self.previous or b not in self.previous or b==self.actor.root:
            self.cache[g]=None;return
        h=self.previous[b]
        self.cache[g]=(h,self.child(h,u))

    def refresh(self,current):
        old=self.previous;children={v:[] for v in old}
        for v,p in old.items():
            self.work['gate_refresh_old_vertices']+=1
            if p is not None:
                children[p].append(v)
        self.previous=dict(current);self.index=TreeIndex(current,self.actor.root)
        self.work['gate_refresh_new_vertices']+=len(current)
        self.epoch+=1;todo=[(self.actor.root,False)]
        for v,inherited in todo:
            changed=inherited or v not in current or current[v]!=old[v]
            if changed:
                self.changed_counts[v]+=1
                assert self.changed_counts[v]<=len(self.actor.vertices)+1
                self.work['gate_funded_endpoint_changes']+=1
                for g in self.ins[v]+self.out[v]:
                    self.work['gate_refresh_incident_groups']+=1
                    if self.stamp[g]!=self.epoch:
                        self.stamp[g]=self.epoch;self._set(g)
            todo.extend((c,changed) for c in children[v])


class FamilyQueryGate(OriginalMinimum):
    '''No inverse query. Preserve the baseline's winning tuple/tie exactly.'''
    def __init__(self,parent,work,actor):
        super().__init__(parent,work);self.actor=actor;self.anchors=actor.anchors
        alive={v//2 for v in parent if v%2};dom=self.anchors.previous
        family_parent={('r',v):None for v in alive}
        for c in alive:
            if c==actor.root:
                continue
            h=dom[c];p=parent[2*c]//2
            a=self.anchors.child(h,p)
            family_parent['i',c]=('r',h) if a is None else ('o',a)
            family_parent['o',c]=('i',c)
        assert len(family_parent)==3*len(alive)-2
        self.forest=CutMarkerForest(family_parent,work)
        self.grounded=set();actor.last_gate=self

    def ground(self,v,value):
        super().ground(v,value)
        assert v not in self.grounded;self.grounded.add(v)
        if v!=0:
            node=('r',v//2) if v%2 else ('i',v//2)
            self.forest.mark(node)

    def query(self,u,v):
        assert u%2 and not v%2 and v not in self.grounded
        actor=self.actor;t=actor.gate_hint
        # The catalog supplies its current token. The other query channel
        # is the head's selected driver. No endpoint dictionary/table.
        if t is None or actor.arcs[t]!=(u//2,v//2):
            tag=actor.driver[v][3]
            assert tag[0]=='arc';t=tag[1]
        assert actor.arcs[t]==(u//2,v//2)
        h,a=self.anchors.cache[actor.owner[t]]
        assert a!=v//2  # Old semantic loops never establish old head values.
        p=('r',h) if a is None else ('o',a)
        q=self.forest.query(p,('i',v//2))
        if q is None:
            self.work['gate_failed_queries']+=1
            return float('inf'),None
        self.work['gate_success_queries']+=1
        result=super().query(u,v)
        assert result[0]==actor.gamma[v]
        return result


class FamilyGatePacketWave(TargetUnionPacketWave):
    '''Same decisions as TargetUnion; cheaper FAILING forward queries.

    Temporary backend binding is an explicit single-threaded prototype
    adapter, not a change to the frozen producer or a checker channel.
    '''
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.anchors=FamilyAnchors(self);self.gate_hint=None;self.last_gate=None

    def _incoming(self,head):
        for t in super()._incoming(head):
            self.gate_hint=t
            yield t

    def delete(self,t):
        original=retained.GroundedPathMinimum
        assert original is OriginalMinimum
        self.gate_hint=None;self.last_gate=None
        retained.GroundedPathMinimum=lambda parent,work:FamilyQueryGate(parent,work,self)
        try:
            super().delete(t)
        finally:
            retained.GroundedPathMinimum=original
        assert self.last_gate is not None
        self.last_gate.forest.close_account()
        if self.group_count[self.owner[t]]==0:
            self.anchors.cache[self.owner[t]]=None
        self.anchors.refresh(self.d)
