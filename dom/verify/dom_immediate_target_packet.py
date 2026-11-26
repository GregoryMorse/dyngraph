'''Native immediate causal-target recheck; the GENERAL residual bill is OPEN.

At most two forward queries per grounding event, with one candidate chosen
from the independently paid genuine target star. No repeated head scan,
oracle, affected-set feed or permanent boundary-record suppression.
Correctness and the separate O(mn log n) overhead: DOM_TARGET_RECHECK.md.
'''
from __future__ import annotations

from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_retained_offer import GroundedPathMinimum,MembershipIndex
from dom_head_target_packet import HeadSettled


class ImmediateTargetPacketWave(SemanticLoopPacketWave):
    def delete(self,t):
        self.recheck_paths=None
        self.recheck_candidate=None
        self.recheck_children=None
        self.recheck_seen=None
        try:
            super().delete(t)
        finally:
            self.recheck_paths=self.recheck_candidate=None
            self.recheck_children=self.recheck_seen=None
        n,deletions=len(self.vertices),self.work['deletions']
        assert self.work['target_recheck_seed_groups']<=self.causal_seed_budget
        assert self.work['target_recheck_shadow_points']<=2*n*deletions
        assert self.work['target_recheck_shadow_edges']<=2*n*deletions
        assert self.work['target_recheck_callbacks']<=2*n*deletions
        assert self.work['target_recheck_queries']<=2*self.work['target_recheck_callbacks']
        assert self.work['target_recheck_hits']<=deletions

    def _prepare_retention(self,parent):
        super()._prepare_retention(parent)
        z=self.target
        if z not in parent or z%2:
            return
        # Candidate discovery is ONE paid genuine-head scan, not a callback
        # rescan. Never ask the index whether a point is currently achievable.
        if self.causal_head is not None:
            potential=GroundedPathMinimum(parent,self.work)
            for v in parent:
                self.work['target_recheck_potential_points']+=1
                if v!=z:
                    potential.ground(v,self.gamma[v])
            g=self.group_first[self.causal_head]
            best=None
            while g is not None:
                self.work['target_recheck_seed_groups']+=1
                t=self._representative(g)
                u,b=self.arcs[t]
                assert b==z//2 and self.es.active[t]
                u=2*u+1
                if u in parent:
                    self.work['target_recheck_seed_queries']+=1
                    value,q=potential.query(u,z)
                    assert value>=self.gamma[z]
                    if value==self.gamma[z]:
                        assert q!=z
                        score=(q,t)
                        if best is None or score<best:
                            best=score
                            self.recheck_candidate=(u,z,0,('arc',t,1))
                g=self.group_next[g]
            # Do not retain a second per-record structure beyond preparation.
            del potential
        membership=MembershipIndex(parent,self.work)
        children={v:[] for v in parent}
        for v in parent:
            if v==0:
                continue
            self.work['target_recheck_descriptor_tests']+=1
            q=self.gparent[v]
            u,b,cost,tag=self.driver[v]
            valid=q in parent and u in parent and b==v
            valid=valid and (tag[0]!='arc' or self.es.active[tag[1]])
            valid=valid and self.gamma[q]+cost==self.gamma[v]
            if valid and membership.on_path(q,u,b):
                children[q].append(v)
        self.recheck_children=children
        self.recheck_seen=set()
        self.recheck_paths=GroundedPathMinimum(parent,self.work)

    def _after_ground_component(self,start,grounded):
        super()._after_ground_component(start,grounded)
        if self.recheck_paths is None:
            return
        self.work['target_recheck_callbacks']+=1
        stack=[start]
        while stack:
            v=stack.pop()
            if v in self.recheck_seen:
                continue
            assert v in grounded
            self.recheck_seen.add(v)
            self.recheck_paths.ground(v,self.gamma[v])
            self.work['target_recheck_shadow_points']+=1
            for c in self.recheck_children[v]:
                self.work['target_recheck_shadow_edges']+=1
                if self.gparent[c]==v and c not in self.recheck_seen:
                    stack.append(c)
        z=self.target
        assert z not in grounded
        tested=set()
        for driver in (self.driver[z],self.recheck_candidate):
            if driver is None:
                continue
            u,b,cost,tag=driver
            if b!=z or tag[0]!='arc' or not self.es.active[tag[1]]:
                continue
            if u not in self.recheck_paths.value or tag[1] in tested:
                continue
            tested.add(tag[1])
            self.work['target_recheck_queries']+=1
            value,q=self.recheck_paths.query(u,z)
            assert value>=self.gamma[z] and cost==0
            if value!=self.gamma[z]:
                continue
            assert q in grounded and q!=z
            self.gparent[z],self.driver[z]=q,driver
            # A single new tight SOURCE-rooted descriptor closes the real
            # target. The existing <=4n restoration produces a FULL answer.
            complete=set(grounded)
            complete.add(z)
            self.work['target_recheck_final_copy_points']+=len(complete)
            self.work['target_recheck_hits']+=1
            self.work['target_recheck_candidate_hits' if driver==self.recheck_candidate
                      else 'target_recheck_selected_hits']+=1
            raise HeadSettled(complete)
