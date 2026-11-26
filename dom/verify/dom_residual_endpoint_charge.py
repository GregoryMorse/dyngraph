'''SLOW post-answer audit of independently funded tail-side input classes.

This does not change a producer or supply it an answer. Tail Gamma and ES
travel are monotone; paying their actual inputs narrows the OPEN residual.
Neither passing Hall cuts nor zero local excess proves a lifetime theorem.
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
import dom_causal_incidence_audit as incidence
from dom_causal_bicycle import traced_audit,composed_family
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_global_causal_credit import classify
from dom_global_credit_policy import quiet_family
from dom_pseudoforest_charge import charge
from dom_firstoffer_shadow import family as shadow
from dom_live_group_attack import family as comb
from dom_closure_decision import reverse_chain
from dom_causal_quiet_reset import family as quiet


class ObservedSemantic(SemanticLoopPacketWave):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.post_flags=[]

    def delete(self,t):
        self.observed_reads=[]
        super().delete(t)
        # The returned answer is fixed. These slow flags NEVER feed repair.
        flags={}
        for h,g in self.observed_reads:
            u,b=self.arcs[self.members[g][0]]
            assert b==h and not self._known_useless(u,b)
            token=self.es.parent_token.get(b)
            primary=token is not None and self.owner[token]==g
            v=u
            while v is not None and v!=b:
                v=self.d.get(v)
            flags[g]=(primary,u not in self.d or v==b)
        self.post_flags.append(flags)

    def _incoming(self,h):
        for t in super()._incoming(h):
            self.observed_reads.append((h,self.owner[t]))
            yield t


def audit(names,arcs,word,work):
    saved=incidence.ObservedHeadTarget
    incidence.ObservedHeadTarget=ObservedSemantic
    try:
        row,*_,actor=traced_audit(names,arcs,word)
    finally:
        incidence.ObservedHeadTarget=saved
    counts=Counter();remaining=[];terminal_step={}
    endpoints=[arcs[members[0]] for members in actor.members]
    for e in row['events']:
        g,step=e['group'],e['step']
        u,b=endpoints[g]
        before=actor.initial_frame if step==0 else actor.frames[step-1]
        after=actor.frames[step]
        primary,terminal=actor.post_flags[step][g]
        if primary:
            kind='primary'
        elif terminal:
            kind='new_terminal'
            assert g not in terminal_step or terminal_step[g]==step
            terminal_step[g]=step
        elif u in before and u in after and after[u]['gamma']>before[u]['gamma']:
            kind='tail_gamma'
        elif u in before and u in after and after[u]['level']>before[u]['level']:
            kind='tail_es'
        else:
            kind='R';remaining.append(e)
        counts[kind]+=1
    G,n=len(actor.members),len(names)
    assert counts['primary']<=4*n*len(word)
    assert counts['new_terminal']<=4*G
    assert counts['tail_gamma']<=4*G*n
    assert counts['tail_es']<=4*G*n
    assert sum(counts.values())==row['U']
    # Independently bounded pools, summed by INITIAL outgoing groups.
    gamma_pool=level_pool=0
    for u,b in endpoints:
        if u not in actor.initial_frame:
            continue  # root or initially unreachable: no tail travel
        first=actor.initial_frame[u]
        alive=[f[u] for f in actor.frames if u in f]
        gamma_pool+=max([first['gamma']]+[f['gamma'] for f in alive])-first['gamma']
        level_pool+=max([first['level']]+[f['level'] for f in alive])-first['level']
    assert 0<=gamma_pool<=G*n and 0<=level_pool<=G*n
    assert counts['tail_gamma']<=4*gamma_pool
    assert counts['tail_es']<=4*level_pool
    reduced=dict(row,U=len(remaining),events=remaining)
    matching=classify(reduced,actor,arcs,word,work)
    matching.pop('witness')
    return dict(n=n,m=len(arcs),G=G,deletions=len(word),filtered_U=row['U'],
        counts=dict(counts),tail_gamma_pool=gamma_pool,tail_es_pool=level_pool,
        R_excess_B=charge(reduced,work)['B'],matching=matching,
        slow_post_answer_observer=True,independent_tail_pools_proved=True,
        residual_bound_proved=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=100)
    parser.add_argument('--seed',type=int,default=20261110)
    parser.add_argument('--output',type=Path,default=HERE/'dom_residual_endpoint_charge_results.json')
    args=parser.parse_args()
    work=Counter();rows=[]
    for k in (4,8,16):
        for name,f in (('comb',comb),('shadow',shadow),('reverse',reverse_chain)):
            ns,aa,ww,*_=f(k,k)
            rows.append(dict(kind=name,k=k,summary=audit(ns,aa,ww,work)))
    for eras in (2,4,8):
        for width in (0,3):
            rows.append(dict(kind='bicycle',k=eras,width=width,
                summary=audit(*composed_family(eras,width),work)))
    rows.append(dict(kind='quiet_reset',summary=audit(*quiet(),work)))
    rows.append(dict(kind='quiet_primary',summary=audit(*quiet_family(32),work)))
    assert rows[-1]['summary']['counts']=={'primary':2,'R':3}
    rng=random.Random(args.seed);totals=Counter();witnesses=[]
    for i in range(args.random):
        n=rng.randrange(2,17);ns=tuple(range(n))
        aa=[e for e in ((u,v) for u in ns for v in ns if rng.random()<.3)
            for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)));rng.shuffle(ww)
        summary=audit(ns,aa,ww,work)
        totals.update(summary['counts']);totals['deletions']+=len(ww)
        totals['maximum_capacity']=max(totals['maximum_capacity'],summary['matching']['capacity'])
        if summary['matching']['capacity']>1:
            witnesses.append(dict(word_id=i,names=ns,arcs=aa,word=ww,summary=summary))
    prior=HERE/'dom_global_credit_policy_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_residual_endpoint_charge.py',)
    result=dict(rows=rows,random_words=args.random,seed=args.seed,totals=dict(totals),
        witnesses=witnesses,work=dict(work),producer_changed=False,
        tail_pool_bound_proved=True,global_Hall_bound_proved=False,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),totals=dict(totals),
        maximum_family_capacity=max(r['summary']['matching']['capacity'] for r in rows),
        general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
