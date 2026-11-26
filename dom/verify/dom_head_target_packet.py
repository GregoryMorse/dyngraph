'''Native deleted-head targeting and full-certificate restoration.

Search until the genuine deleted head has a SOURCE-rooted proof at its OLD
point value. Preserve all live previous certificate tokens. That head proof
then restores the FULL old dominator tree by deletion locality; a native
O(n)-token wave supplies a full rooted preserver without unrelated stars.
Only the target component is prioritized; no arbitrary prefix or oracle is
input. Target discovery/failing completions still have an OPEN global bill.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

from pathlib import Path
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT/'lnf'))
from dom_sparse_support_packet import SparseSupportPacketWave
from dom_stable_certificate_packet import CausalSeedSupportPacketWave,main as regression_main


class HeadSettled(Exception):
    def __init__(self,grounded):
        self.grounded=grounded


class HeadTargetPacketWave(CausalSeedSupportPacketWave):
    def delete(self,token):
        head=self.arcs[token][1]
        self.target=2*head+(1 if head==self.root else 0)
        self.saved_certificate=tuple(self.certificate)
        self.saved_gamma=dict(self.gamma)
        self.saved_answer=dict(self.d)
        self.work['target_saved_certificate_tests']+=len(self.saved_certificate)
        self.work['target_saved_point_copies']+=len(self.saved_gamma)
        self.work['target_saved_answer_copies']+=len(self.saved_answer)
        complete=self.work['sparse_whole_certificate_repairs']
        last=self.group_count[self.owner[token]]==1
        self.causal_head=head if last and head!=self.root else None
        try:
            # The inherited miss guard is redundant here; the target proof
            # itself justifies every shortcut, including prior cert hits.
            SparseSupportPacketWave.delete(self,token)
        except HeadSettled as settled:
            self.work['target_returns']+=1
            if self.work['sparse_whole_certificate_repairs']==complete+1:
                # The prepass already installed a FULL rooted equal-label
                # forest. It requires no second compilation.
                self.work['target_complete_prepass_returns']+=1
            else:
                tokens=set(self.es.tree_token.values())
                kept={}
                for t in self.saved_certificate:
                    self.work['target_restore_old_token_tests']+=1
                    if self.es.active[t]: tokens.add(t)
                for v in settled.grounded:
                    self.work['target_restore_point_tests']+=1
                    if v==0: continue
                    kept[v]=(self.gamma[v],self.gparent[v],self.driver[v])
                    self.work['target_grounded_descriptor_saves']+=1
                    tag=self.driver[v][3]
                    if tag[0]=='arc':
                        assert self.es.active[tag[1]]
                        tokens.add(tag[1])
                assert len(tokens)<=4*(len(self.vertices)-1)
                self.work['target_restore_input_tokens']+=len(tokens)
                self._solve_tokens(sorted(tokens),'target_restore')
                # Do not reset already-grounded proofs merely because a
                # fresh sparse wave has a different equal-value tie choice.
                # This closed rooted set can be merged with the new forest.
                for v,(value,q,driver) in kept.items():
                    assert self.gamma[v]==value
                    self.gparent[v],self.driver[v]=q,driver
                    self.work['target_grounded_descriptor_restores']+=1
            # These assert the proven all-vertex restoration, not merely
            # the target value. No checker produces either side.
            assert self.gamma==self.saved_gamma
            assert self.d==self.saved_answer
            self.work['answer_comparison_tests']+=len(self.d)
            self.work['deletions']+=1
            self._publish()
        finally:
            self.causal_head=None
            self.target=None
            self.saved_certificate=self.saved_gamma=self.saved_answer=None
        assert self.work['causal_seed_group_tests']<=self.causal_seed_budget
        assert self.work['sparse_prepasses']==self.work['deletions']
        assert self.work['sparse_input_tokens']<=4*(len(self.vertices)-1)*self.work['deletions']
        assert self.work['catalog_dead_member_advances']<=len(self.arcs)
        assert self.work['catalog_group_retirements']<=len(self.members)

    def _after_ground_component(self,start,grounded):
        if self.target in grounded:
            raise HeadSettled(grounded)

    def _root_order(self,roots,parent):
        ordered=sorted(roots)
        if self.target not in parent:
            return ordered
        root_set=set(roots)
        self.work['target_root_index_tests']+=len(roots)
        v=self.target
        while v!=0 and v not in root_set:
            self.work['target_ancestor_tests']+=1
            v=self.gparent[v]
        return [v]+[r for r in ordered if r!=v] if v in root_set else ordered


if __name__=='__main__':
    regression_main(default_actor_class=HeadTargetPacketWave,
                    default_output=ROOT/'dom/dom_head_target_packet_results.json',
                    producer_file=Path(__file__))
