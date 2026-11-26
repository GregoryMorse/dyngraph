'''SLOW independent comparison and lifetime-account audit for target recheck.

Exact answers are fixed before every checker and charge classification.
The producer's added overhead is independently bounded; general R is OPEN.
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
from dom_immediate_target_packet import ImmediateTargetPacketWave
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_global_credit_policy import quiet_family
from dom_causal_bicycle import composed_family
from dom_causal_quiet_reset import family as quiet_reset
from dom_live_group_attack import family as comb
from dom_firstoffer_shadow import family as shadow
from dom_closure_decision import reverse_chain
from dom_retained_packet import checker,support_checker
from dom_live_group_packet import catalog_checker
from dom_frontier_wave import NoOracle


def frontier_family(k,heads):
    assert k>=1 and heads>=1
    hs=[4]+list(range(8,8+heads-1))
    ts=[2,7]+list(range(8+heads-1,8+heads+k-2))
    ns=(0,1,3,5,6)+tuple(hs)+tuple(ts)
    aa=[(0,1),(0,5),(1,3),(5,6)]
    aa +=[(6,t) for t in ts]+[(3,h) for h in hs]
    aa +=[(3,t) for t in ts]+[(hs[0],t) for t in ts]
    aa +=[(t,h) for t in ts for h in hs]+[(t,3) for t in ts]
    assert len(set(aa))==len(aa) and len(ns)==k+heads+6
    assert len(aa)==4*k+8+heads*(k+2)
    # Leave one right-channel tail alive: all levels and dominators are flat.
    return ns,aa,[aa.index((6,t)) for t in ts[:-1]]


def compare(ns,aa,ww,work,root=0,flat=False):
    traps=Counter()
    with NoOracle(traps):
        old=SemanticLoopPacketWave(ns,aa,root)
        new=ImmediateTargetPacketWave(ns,aa,root)
    initial_answer,initial_gamma=dict(old.d),dict(old.gamma)
    initial_dist=dict(old.es.distance)
    for t in ww:
        with NoOracle(traps):
            old.delete(t);new.delete(t)
        # Fixed full outputs precede ALL truth/certificate checks.
        for actor in (old,new):
            checker(actor);support_checker(actor);catalog_checker(actor)
        assert (old.d,old.gamma)==(new.d,new.gamma)
        if flat:
            assert old.d==initial_answer and old.gamma==initial_gamma
            assert old.es.distance==initial_dist
        work['equal_checked_prefixes']+=1
    assert traps['live_oracle_calls']==0
    return dict(n=len(ns),m=len(aa),deletions=len(ww),
        old_star_input=old.work['catalog_live_group_yields'],
        new_star_input=new.work['catalog_live_group_yields'],
        hits=new.work['target_recheck_hits'],candidate_hits=new.work['target_recheck_candidate_hits'],
        selected_hits=new.work['target_recheck_selected_hits'],
        seed_input=new.work['target_recheck_seed_groups'],
        callbacks=new.work['target_recheck_callbacks'],queries=new.work['target_recheck_queries'],
        shadow_points=new.work['target_recheck_shadow_points'],
        live_oracle_calls=0,complete_certificate_exact=True,general_bound_closed=False)


class ObservedImmediate(endpoint.ObservedSemantic,ImmediateTargetPacketWave):
    '''The old post-answer observer delegates through the NEW producer.

    MRO: observer -> immediate recheck -> semantic filter -> frozen baseline.
    No observer field is read by any of the production methods.
    '''
    pass


def census(ns,aa,ww,work):
    saved=endpoint.ObservedSemantic
    endpoint.ObservedSemantic=ObservedImmediate
    try:
        return endpoint.audit(ns,aa,ww,work)
    finally:
        endpoint.ObservedSemantic=saved


def decoy_guard(work):
    '''A legal proper-point candidate can remain dormant at the first win.

    Do not reinterpret two forward probes as a COMPLETE target-minimum
    operation. The unchanged baseline is what finishes this guard.
    '''
    _,aa,ww=quiet_family(0)
    ns=(0,1,2,3,8,4,5,6,7)
    aa=aa+[(3,8),(2,8),(4,8),(8,2)]
    class Trace(ImmediateTargetPacketWave):
        def __init__(self,*args,**kw):
            self.callback_trace=[]
            super().__init__(*args,**kw)
        def _after_ground_component(self,start,grounded):
            row=dict(start=start,head4_grounded=2*self.index[4] in grounded,
                decoy8_grounded=2*self.index[8] in grounded,
                target_grounded=self.target in grounded)
            candidate=self.recheck_candidate
            if candidate is not None:
                u,b=self.arcs[candidate[3][1]]
                row['candidate']=(self.names[u],self.names[b])
            before=self.work['target_recheck_hits']
            try:
                super()._after_ground_component(start,grounded)
            finally:
                row['hit']=self.work['target_recheck_hits']-before
                self.callback_trace.append(row)
    traps=Counter()
    with NoOracle(traps):
        old=SemanticLoopPacketWave(ns,aa)
        new=Trace(ns,aa)
    before_d,before_gamma=dict(new.d),dict(new.gamma)
    with NoOracle(traps):
        old.delete(ww[0]);new.delete(ww[0])
    for actor in (old,new):
        checker(actor);support_checker(actor);catalog_checker(actor)
    assert (old.d,old.gamma)==(new.d,new.gamma)==(before_d,before_gamma)
    assert new.work['target_recheck_hits']==0
    assert old.work['catalog_live_group_yields']==new.work['catalog_live_group_yields']==13
    first=next(e for e in new.callback_trace if e['head4_grounded'])
    assert first['candidate']==(8,2) and not first['decoy8_grounded']
    assert not first['target_grounded'] and first['hit']==0
    assert traps['live_oracle_calls']==0
    work['equal_checked_prefixes']+=1
    return dict(names=ns,arcs=aa,word=ww,trace=new.callback_trace,
        old_star_input=13,new_star_input=13,hits=0,
        candidate_is_not_complete=True,complete_certificate_exact=True,
        not_a_general_bound_refutation=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=100)
    parser.add_argument('--seed',type=int,default=20261111)
    parser.add_argument('--exhaustive-four',action='store_true')
    parser.add_argument('--output',type=Path,default=HERE/'dom_immediate_target_audit_results.json')
    args=parser.parse_args()
    work=Counter();rows=[]
    decoy=decoy_guard(work)
    for H in (0,1,8,32,64):
        row=compare(*quiet_family(H),work)
        assert (row['old_star_input'],row['new_star_input'],row['hits'])==(9,7,1)
        rows.append(dict(kind='quiet_primary',width=H,summary=row))
    for k in (1,2,4,8,16):
        for H in (1,8):
            ns,aa,ww=frontier_family(k,H)
            row=compare(ns,aa,ww,work,flat=True)
            assert row['hits']==row['candidate_hits']==k
            rows.append(dict(kind='frontier',k=k,width=H,summary=row,
                residual=census(ns,aa,ww,work)))
    assert next(r for r in rows if r['kind']=='frontier' and r['k']==1 and r['width']==8)['summary']['new_star_input']==8
    for name,f,k,width in (('bicycle',composed_family,2,3),
            ('bicycle',composed_family,8,3),('comb',comb,16,16),
            ('shadow',shadow,16,16),('reverse',reverse_chain,16,16)):
        ns,aa,ww,*_=f(k,width)
        rows.append(dict(kind=name,k=k,width=width,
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
        row=compare(ns,aa,ww,work)
        summary=census(ns,aa,ww,work)
        for key in ('deletions','old_star_input','new_star_input','hits','seed_input','queries'):
            totals[key]+=row[key]
        totals.update(summary['counts'])
        totals['maximum_capacity']=max(totals['maximum_capacity'],summary['matching']['capacity'])
        if summary['matching']['capacity']>1:
            failures.append(dict(word_id=i,names=ns,arcs=aa,word=ww,summary=summary))
    exhaustive=0
    if args.exhaustive_four:
        choices=[(u,v) for u in range(4) for v in range(4) if u!=v]
        for mask in range(1<<len(choices)):
            aa=[e for i,e in enumerate(choices) if mask>>i&1]
            for t in range(len(aa)):
                compare(tuple(range(4)),aa,[t],work)
                exhaustive+=1
        assert exhaustive==24576
    prior=HERE/'dom_residual_endpoint_charge_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_immediate_target_packet.py','dom_immediate_target_audit.py')
    result=dict(rows=rows,decoy_guard=decoy,random_words=args.random,seed=args.seed,totals=dict(totals),
        failures=failures,exhaustive_four=exhaustive,work=dict(work),
        baseline_unchanged=True,added_overhead_independently_proved=True,
        global_Hall_bound_proved=False,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),totals=dict(totals),
        exhaustive_four=exhaustive,general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
