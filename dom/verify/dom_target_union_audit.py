'''SLOW independent fixed-target catalog/completeness/certificate checks.

Checker data never chooses a production operation. The global R bound is
OPEN even when the common-endpoint catalog is complete at every callback.
'''
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
import dom_residual_endpoint_charge as endpoint
from dom_target_union_packet import TargetUnionPacketWave
from dom_immediate_target_packet import ImmediateTargetPacketWave
from dom_immediate_target_audit import frontier_family
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_global_credit_policy import quiet_family
from dom_causal_bicycle import composed_family
from dom_causal_quiet_reset import family as quiet_reset
from dom_live_group_attack import family as comb
from dom_firstoffer_shadow import family as shadow
from dom_closure_decision import reverse_chain
from dom_retained_offer import MembershipIndex
from dom_head_target_packet import HeadSettled
from dom_retained_packet import checker,support_checker
from dom_live_group_packet import catalog_checker
from dom_frontier_wave import NoOracle


class CheckedUnion(TargetUnionPacketWave):
    '''Postconstruction assertions ONLY; no checker field feeds a method.'''
    def _prepare_retention(self,parent):
        super()._prepare_retention(parent)
        if self.target_union is None:
            return
        check=MembershipIndex(parent,Counter())
        # Build the truth independently by physical tokens and on-path tests,
        # not by rerooting/postorder or the producer's group catalog.
        incoming=[t for t,(u,b) in enumerate(self.arcs)
            if self.es.active[t] and 2*b==self.target and 2*u+1 in parent]
        for q in parent:
            expected=any(check.on_path(q,2*self.arcs[t][0]+1,self.target)
                for t in incoming)
            assert (q in self.target_union)==expected
            if expected:
                u,b,cost,tag=self.target_union[q]
                assert tag[1] in incoming and cost==0 and b==self.target
                assert check.on_path(q,u,b)

    def _after_ground_component(self,start,grounded):
        enabled=self.target_union is not None and self.target not in grounded
        expected=enabled and any(q in self.target_union and
            self.gamma[q]==self.gamma[self.target] for q in grounded)
        try:
            super()._after_ground_component(start,grounded)
        except HeadSettled:
            assert expected or self.target in grounded
            raise
        else:
            assert not expected  # Even a non-chosen record must be exposed.


class ObservedUnion(endpoint.ObservedSemantic,TargetUnionPacketWave):
    pass


def census(ns,aa,ww,work):
    saved=endpoint.ObservedSemantic;endpoint.ObservedSemantic=ObservedUnion
    try:
        return endpoint.audit(ns,aa,ww,work)
    finally:
        endpoint.ObservedSemantic=saved


def compare(ns,aa,ww,work,root=0,flat=False):
    traps=Counter()
    with NoOracle(traps):
        old=SemanticLoopPacketWave(ns,aa,root)
        new=CheckedUnion(ns,aa,root)
    initial=(dict(old.d),dict(old.gamma),dict(old.es.distance))
    for t in ww:
        with NoOracle(traps):
            old.delete(t);new.delete(t)
        for actor in (old,new):
            checker(actor);support_checker(actor);catalog_checker(actor)
        assert (old.d,old.gamma)==(new.d,new.gamma)
        if flat:
            assert (old.d,old.gamma,old.es.distance)==initial
        work['equal_checked_prefixes']+=1
    assert traps['live_oracle_calls']==0
    return dict(n=len(ns),m=len(aa),deletions=len(ww),
        old_star_input=old.work['catalog_live_group_yields'],
        new_star_input=new.work['catalog_live_group_yields'],
        hits=new.work['target_union_hits'],seed_input=new.work['target_union_seed_groups'],
        callbacks=new.work['target_union_callbacks'],
        shadow_points=new.work['target_union_shadow_points'],
        live_oracle_calls=0,complete_certificate_exact=True,
        fixed_target_entry_complete=True,general_bound_closed=False)


def decoy(work):
    _,aa,ww=quiet_family(0)
    ns=(0,1,2,3,8,4,5,6,7);aa=aa+[(3,8),(2,8),(4,8),(8,2)]
    row=compare(ns,aa,ww,work,flat=True)
    assert row['hits']==1
    traps=Counter()
    with NoOracle(traps):
        earlier=ImmediateTargetPacketWave(ns,aa)
        earlier.delete(ww[0])
    checker(earlier);support_checker(earlier);catalog_checker(earlier)
    assert earlier.work['target_recheck_hits']==0
    return dict(names=ns,arcs=aa,word=ww,summary=row,
        earlier_input=earlier.work['catalog_live_group_yields'],earlier_hits=0)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=100)
    p.add_argument('--seed',type=int,default=20261112)
    p.add_argument('--exhaustive-four',action='store_true')
    p.add_argument('--output',type=Path,default=HERE/'dom_target_union_audit_results.json')
    args=p.parse_args();work=Counter();rows=[]
    decoy_row=decoy(work)
    for H in (0,1,8,32,64):
        row=compare(*quiet_family(H),work)
        assert row['hits']==1
        rows.append(dict(kind='quiet_primary',width=H,summary=row))
    for k in (1,2,4,8,16):
        for H in (1,8):
            ns,aa,ww=frontier_family(k,H)
            row=compare(ns,aa,ww,work,flat=True)
            assert row['hits']==k
            rows.append(dict(kind='frontier',k=k,width=H,summary=row,
                residual=census(ns,aa,ww,work)))
    for name,f,k,H in (('bicycle',composed_family,2,3),
            ('bicycle',composed_family,8,3),('comb',comb,16,16),
            ('shadow',shadow,16,16),('reverse',reverse_chain,16,16)):
        ns,aa,ww,*_=f(k,H)
        rows.append(dict(kind=name,k=k,width=H,
            summary=compare(ns,aa,ww,work),residual=census(ns,aa,ww,work)))
    rows.append(dict(kind='quiet_reset',summary=compare(*quiet_reset(),work),
        residual=census(*quiet_reset(),work)))
    for ns,aa,ww,root in (
        (tuple(range(6)),[(3,0),(3,1),(0,2),(1,2),(2,4),(4,0),(4,4),(4,5)],
            [2,5,6,0,3,1,4,7],3),
        ((None,0,'a',('b',1)),[(None,0),(0,'a'),('a',0),('a',('b',1)),
            (('b',1),('b',1)),(None,('b',1))],[2,4,0,3,1,5],None)):
        rows.append(dict(kind='root_guard',summary=compare(ns,aa,ww,work,root)))
    rng=random.Random(args.seed);totals=Counter();failures=[]
    for i in range(args.random):
        n=rng.randrange(2,17);ns=tuple(range(n))
        aa=[e for e in ((u,v) for u in ns for v in ns if rng.random()<.3)
            for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)));rng.shuffle(ww)
        row=compare(ns,aa,ww,work);account=census(ns,aa,ww,work)
        for key in ('deletions','old_star_input','new_star_input','hits','seed_input'):
            totals[key]+=row[key]
        totals.update(account['counts'])
        totals['maximum_capacity']=max(totals['maximum_capacity'],account['matching']['capacity'])
        if account['matching']['capacity']>1:
            failures.append(dict(word_id=i,names=ns,arcs=aa,word=ww,summary=account))
    exhaustive=0
    if args.exhaustive_four:
        choices=[(u,v) for u in range(4) for v in range(4) if u!=v]
        for mask in range(1<<len(choices)):
            aa=[e for i,e in enumerate(choices) if mask>>i&1]
            for t in range(len(aa)):
                compare(tuple(range(4)),aa,[t],work);exhaustive+=1
        assert exhaustive==24576
    prior=HERE/'dom_immediate_target_audit_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_target_union_packet.py','dom_target_union_audit.py')
    result=dict(rows=rows,decoy_guard=decoy_row,random_words=args.random,seed=args.seed,
        totals=dict(totals),failures=failures,exhaustive_four=exhaustive,work=dict(work),
        fixed_target_entry_proved=True,added_overhead_independently_proved=True,
        global_Hall_bound_proved=False,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),decoy=decoy_row['summary'],
        totals=dict(totals),exhaustive_four=exhaustive,general_bound_closed=False,
        output=str(args.output))))


if __name__=='__main__':
    main()
