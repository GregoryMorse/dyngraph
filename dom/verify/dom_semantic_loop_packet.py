'''Decremental-only retirement of provably useless discovery groups.

Use the PREVIOUS exact dominator tree, never a current-answer oracle. If
head b already dominates tail u, u->b occurs on no simple root path and
remains useless under every subsequent deletion. Physical catalogs/ES
are preserved; only discovery links retire. The complete time bound still
contains the genuinely non-loop residual U. This is NOT general closure.
'''
from __future__ import annotations

from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_head_target_packet import HeadTargetPacketWave


class SemanticLoopPacketWave(HeadTargetPacketWave):
    def __init__(self,names,arcs,root=0):
        super().__init__(names,arcs,root)
        self.discovery_prev=list(self.group_prev)
        self.discovery_next=list(self.group_next)
        self.discovery_first=dict(self.group_first)
        self.discovery_enabled=[True]*len(self.members)
        self.work['loop_discovery_initial_words']+=3*len(self.members)+len(self.vertices)
        self._known_dom_index()
        for g in range(len(self.members)):
            self.work['loop_initial_group_tests']+=1
            u,b=self.arcs[self.members[g][0]]
            if self._known_useless(u,b):
                self._retire(g,True)
        self._loop_assertions()

    def _known_dom_index(self):
        '''O(n) native index of the PRE-update answer, including deep trees.'''
        children={v:[] for v in self.d}
        for v,p in self.d.items():
            self.work['loop_index_vertices']+=1
            if p is not None:
                children[p].append(v)
        self.loop_tin,self.loop_tout={},{}
        stack=[(self.root,False)]
        tick=0
        while stack:
            v,closing=stack.pop()
            if closing:
                self.loop_tout[v]=tick
            else:
                self.loop_tin[v]=tick;tick+=1
                stack.append((v,True))
                stack.extend((c,False) for c in reversed(children[v]))
        assert len(self.loop_tin)==len(self.d)

    def _known_useless(self,u,b):
        if u not in self.loop_tin or b not in self.loop_tin:
            return True  # deletion cannot revive an unreachable endpoint
        return self.loop_tin[b]<=self.loop_tin[u]<self.loop_tout[b]

    def _retire(self,g,semantic):
        assert self.discovery_enabled[g]
        b=self.arcs[self.members[g][0]][1]
        prev,nxt=self.discovery_prev[g],self.discovery_next[g]
        if prev is None:
            self.discovery_first[b]=nxt
        else:
            self.discovery_next[prev]=nxt
        if nxt is not None:
            self.discovery_prev[nxt]=prev
        self.discovery_prev[g]=self.discovery_next[g]=None
        self.discovery_enabled[g]=False
        self.work['loop_permanent_retires' if semantic else 'loop_physical_retires']+=1
        self.work['loop_discovery_unlinks']+=1

    def delete(self,token):
        self._known_dom_index()
        g=self.owner[token]
        if self.group_count[g]==1 and self.discovery_enabled[g]:
            self._retire(g,False)
        super().delete(token)
        self._loop_assertions()

    def _incoming(self,head):
        g=self.discovery_first[head]
        while g is not None:
            nxt=self.discovery_next[g]
            assert self.discovery_enabled[g] and self.group_count[g]>0
            self.work['loop_discovery_group_tests']+=1
            u,b=self.arcs[self.members[g][0]]
            assert b==head
            if self._known_useless(u,b):
                self._retire(g,True)
            else:
                self.work['catalog_live_group_yields']+=1
                self.work['loop_discovery_yields']+=1
                yield self._representative(g)
            g=nxt

    def _loop_assertions(self):
        assert self.work['loop_discovery_unlinks']<=len(self.members)
        assert self.work['loop_discovery_group_tests']<=self.work['loop_discovery_yields']+self.work['loop_permanent_retires']
        assert self.work['loop_initial_group_tests']==len(self.members)
        assert self.work['loop_index_vertices']<=len(self.vertices)*(self.work['deletions']+1)
