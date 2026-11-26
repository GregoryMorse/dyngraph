'''Preserve intact SOURCE-rooted proofs across the sparse prepass.

This is a separate native constructor, not a modification of the frozen
HeadTarget baseline. A fresh solver's equal-value tie is not a causal loss.
The general residual-star/cycle-return budget remains OPEN.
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
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT/'lnf'))
from dom_head_target_packet import HeadTargetPacketWave
from dom_retained_offer import MembershipIndex


class PersistentRootPacketWave(HeadTargetPacketWave):
    '''Old live tight rooted descriptors have priority over new solver ties.'''

    def _prepare_retention(self,parent):
        index=MembershipIndex(parent,self.work)
        children={v:[] for v in parent}
        for v in parent:
            if v==0:
                continue
            self.work['persistent_old_descriptor_tests']+=1
            q=self.gparent[v]
            u,head,cost,tag=self.driver[v]
            valid=q in parent and u in parent and head==v
            valid=valid and (tag[0]!='arc' or self.es.active[tag[1]])
            valid=valid and self.gamma[q]+cost==self.gamma[v]
            if valid and index.on_path(q,u,head):
                children[q].append(v)
        rooted={0}
        stack=[0]
        while stack:
            q=stack.pop()
            self.work['persistent_rooted_point_visits']+=1
            for v in children[q]:
                assert v not in rooted
                rooted.add(v)
                stack.append(v)
        kept={v:(self.gamma[v],self.gparent[v],self.driver[v])
              for v in rooted if v!=0}
        self.work['persistent_saved_descriptors']+=len(kept)
        super()._prepare_retention(parent)
        for v,(value,q,e) in kept.items():
            # These tokens were present in K. A live tight rooted proof and
            # feasible old potentials sandwich its sparse result to value.
            assert self.gamma[v]==value and q in rooted
            if (self.gparent[v],self.driver[v])!=(q,e):
                self.work['persistent_solver_tie_resets_suppressed']+=1
            self.gparent[v],self.driver[v]=q,e
            self.work['persistent_restored_descriptors']+=1


class ObservedPersistent(PersistentRootPacketWave):
    '''SLOW observer fields do not participate in the producer's choices.'''

    def delete(self,token):
        self.observed_reads=[]
        super().delete(token)

    def _incoming(self,head):
        for token in super()._incoming(head):
            self.observed_reads.append((head,self.owner[token]))
            yield token


def audit(names,arcs,word,root=0,**kwargs):
    import dom_causal_incidence_audit as incidence
    previous=incidence.ObservedHeadTarget
    incidence.ObservedHeadTarget=ObservedPersistent
    try:
        return incidence.audit(names,arcs,word,root,**kwargs)
    finally:
        incidence.ObservedHeadTarget=previous


def compare(names,arcs,word,root=0,**kwargs):
    from dom_causal_incidence_audit import audit as baseline
    from dom_causal_charge_guard import charge_account
    old,*_=baseline(names,arcs,word,root,details=True,**kwargs)
    new,_,_,actor=audit(names,arcs,word,root,details=True,**kwargs)
    work=actor.work
    assert work['persistent_old_descriptor_tests']<=2*len(names)*len(word)
    assert work['persistent_rooted_point_visits']<=2*len(names)*len(word)
    assert work['persistent_saved_descriptors']==work['persistent_restored_descriptors']
    return dict(n=len(names),m=len(arcs),deletions=len(word),
                baseline_U=old['U'],persistent_U=new['U'],
                baseline_charge=charge_account(old),persistent_charge=charge_account(new),
                baseline_star=old['observer_work'].get('all_observed_star_reads',0),
                persistent_star=new['observer_work'].get('all_observed_star_reads',0),
                work=dict(work))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=200)
    parser.add_argument('--max-n',type=int,default=18)
    parser.add_argument('--seed',type=int,default=20261102)
    parser.add_argument('--exhaustive-four',action='store_true')
    parser.add_argument('--output',type=Path,
                        default=ROOT/'dom/dom_persistent_root_packet_results.json')
    args=parser.parse_args()
    from dom_closure_decision import reverse_chain
    from dom_causal_charge_guard import cycle_seed
    from dom_cycle_composition import family as composition
    from dom_firstoffer_shadow import family as shadow
    from dom_live_group_attack import family as comb
    from dom_primary_splice import returning_family
    from dom_retained_packet import staircase
    from dom_support_mass_packet import run
    from dom_sparse_support_packet import seed
    rows=[]
    for k in (3,4,8,16):
        ns,aa,ww,*_=reverse_chain(k,2)
        rows.append(dict(kind='reverse_chain',k=k,
                         **compare(ns,aa,ww,flat=True,fixed_tree=True)))
        ns,aa,ww,*_=comb(k,k)
        rows.append(dict(kind='source_comb',k=k,**compare(ns,aa,ww)))
        for graded in (False,True):
            ns,aa,ww,*_=shadow(k,k,graded)
            rows.append(dict(kind='source_shadow',k=k,graded=graded,
                             **compare(ns,aa,ww,flat=True,fixed_tree=True)))
        ns,aa,ww=staircase(k)
        rows.append(dict(kind='staircase',k=k,**compare(ns,aa,ww)))
    for k in (1,4,12):
        ns,aa,ww,_=returning_family(k)
        rows.append(dict(kind='returning_splice',k=k,**compare(ns,aa,ww,root='r')))
    rows.append(dict(kind='depth_seed',**compare(*seed())))
    rows.append(dict(kind='fixed_tree_cycle',**compare(*cycle_seed(),fixed_tree=True)))
    for hidden in (False,True):
        for k in (2,4,8):
            ns,aa,ww=composition(k,7,hidden)
            ww=[aa.index(e) for e in ww]
            rows.append(dict(kind='cycle_composition',copies=k,hidden=hidden,
                             **compare(ns,aa,ww,fixed_tree=True)))
    guards=[(('a',0,'b'),[('a',0),(0,'b'),('a','b'),('b',0)],[0,3,2,1],'a'),
            ((0,'a',('b',2)),[(0,'a'),('a',('b',2)),(0,('b',2)),
                             (0,('b',2)),(('b',2),('b',2))],[2,0,4,1,3],0),
            (tuple(range(129)),[(v,v+1) for v in range(128)]+[(0,128)],
             [63,128]+[v for v in range(128) if v!=63],0)]
    for ns,aa,ww,root in guards:
        rows.append(dict(kind='guard',**compare(ns,aa,ww,root)))
    rng=random.Random(args.seed)
    totals=Counter()
    work=Counter()
    for _ in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        ns=tuple(range(n))
        aa=[e for e in ((u,v) for u in ns for v in ns if rng.random()<.27)
            for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)))
        rng.shuffle(ww)
        row=compare(ns,aa,ww)
        for key in ('deletions','baseline_U','persistent_U','baseline_star','persistent_star'):
            totals[key]+=row[key]
        work.update(row['work'])
    result=dict(rows=rows,seed=args.seed,words=args.random,
                totals=dict(totals),work=dict(work),
                preserve_intact_rooted_proofs=True,linear_producer_scratch=True,
                observer_is_slow=True,observer_linear_space_claim=False,
                general_bound_closed=False)
    if args.exhaustive_four:
        pairs=[(u,v) for u in range(4) for v in range(4) if u!=v]
        checked=0
        for mask in range(1<<len(pairs)):
            aa=[e for i,e in enumerate(pairs) if mask>>i&1]
            for token in range(len(aa)):
                run(tuple(range(4)),aa,[token],actor_class=PersistentRootPacketWave)
                checked+=1
        assert checked==24576
        result['exhaustive_four_transitions']=checked
    dependencies=('dom_persistent_root_packet.py','dom_head_target_packet.py',
                  'dom_stable_certificate_packet.py','dom_sparse_support_packet.py',
                  'dom_support_mass_packet.py','dom_live_group_packet.py',
                  'dom_retained_packet.py','dom_retained_offer.py','dom_overlap_wave.py',
                  'dom_causal_incidence_audit.py','dom_causal_charge_guard.py',
                  'dom_cycle_composition.py','dom_closure_decision.py')
    result['source_sha256']={name:hashlib.sha256((ROOT/'dom'/name).read_bytes()).hexdigest()
                             for name in dependencies}
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,**dict(totals),
                         tie_resets_suppressed=work['persistent_solver_tie_resets_suppressed'],
                         exhaustive_four_transitions=result.get('exhaustive_four_transitions'),
                         general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
