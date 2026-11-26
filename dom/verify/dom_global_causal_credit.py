'''SLOW symmetric cross-record credit audit; never a producer or oracle.

An actual distinct U incidence (tested group g, deleted group d) may use
one of four initial credits: (g, either endpoint of d), or (d, either
endpoint of g). A uniform capacity theorem would close the time bound.
That theorem is UNPROVED. Arbitrary temporally acyclic relations refute
a purely combinatorial version, so a proof must use the native wave.
'''
from __future__ import annotations

import argparse
from collections import Counter,defaultdict
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
from dom_causal_incidence_audit import audit
from dom_causal_orientation import minimum_capacity
from dom_causal_bicycle import composed_family
from dom_firstoffer_shadow import family as shadow
from dom_live_group_attack import family as comb
from dom_closure_decision import reverse_chain
from dom_causal_quiet_reset import family as quiet


def choices(g,d,group_endpoints):
    u,v=group_endpoints[g]
    x,y=group_endpoints[d]
    return tuple(dict.fromkeys(((g,x),(g,y),(d,u),(d,v))))


def classify(row,actor,arcs,word,work):
    endpoints={g:tuple(actor.names[v] for v in actor.arcs[ts[0]])
               for g,ts in enumerate(actor.members)}
    reads=Counter()
    per_step=defaultdict(dict)
    for event in row['events']:
        g,d=event['group'],actor.owner[word[event['step']]]
        assert endpoints[d]==tuple(arcs[word[event['step']]])
        reads[g,d]+=1
        per_step[event['step']][g]=endpoints[g]
    assert sum(reads.values())==row['U']
    phases=max(reads.values(),default=0)
    assert phases<=4
    relation=[dict(g=g,d=d,choices=choices(g,d,endpoints)) for g,d in reads]
    capacity,cut=minimum_capacity([e['choices'] for e in relation],work)
    assert len(relation)<=capacity*len(actor.members)*row['n']
    per_step_capacities=[]
    for step,groups in per_step.items():
        c,local_cut=minimum_capacity(list(groups.values()),work)
        per_step_capacities.append(dict(step=step,capacity=c,
            groups=len(groups),cut_below=local_cut))
    return dict(n=row['n'],m=row['m'],G=len(actor.members),U=row['U'],
                distinct=len(reads),max_phases=phases,capacity=capacity,
                cut_below=cut,
                maximum_step_capacity=max((e['capacity'] for e in per_step_capacities),default=0),
                step_capacities=per_step_capacities,
                uniform_capacity_proved=False,
                witness=relation if capacity>1 else [])


def synthetic_guards(work):
    rows=[]
    for n in (4,6,8):
        endpoints=[(u,v) for u in range(n) for v in range(n) if u!=v]
        G=len(endpoints)
        # d dies earlier than g: no record is tested after its own death.
        relation=[choices(g,d,endpoints) for g in range(G) for d in range(g)]
        capacity,cut=minimum_capacity(relation,work)
        assert capacity>1
        assert capacity*G*n>=len(relation)
        rows.append(dict(n=n,G=G,incidences=len(relation),capacity=capacity,
                         cut_below=cut,temporal_DAG=True,not_a_legal_DOM_word=True))
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=100)
    parser.add_argument('--max-n',type=int,default=16)
    parser.add_argument('--seed',type=int,default=20261108)
    parser.add_argument('--output',type=Path,default=HERE/'dom_global_causal_credit_results.json')
    args=parser.parse_args()
    work,totals=Counter(),Counter()
    synthetic=synthetic_guards(work)
    fixtures=[]
    for e in (2,4,8):
        for w in (0,3):
            fixtures.append(('bicycle',e,w,*composed_family(e,w)))
    for k in (4,8,16):
        fixtures.append(('shadow',k,0,*shadow(k,k)[:3]))
        fixtures.append(('comb',k,0,*comb(k,k)[:3]))
        fixtures.append(('reverse',k,0,*reverse_chain(k,k)[:3]))
    fixtures.append(('quiet',0,0,*quiet()))
    rows=[]
    for name,k,w,names,arcs,word in fixtures:
        row,*_,actor=audit(names,arcs,word,details=True)
        rows.append(dict(kind=name,k=k,width=w,
                         summary=classify(row,actor,arcs,word,work)))
    rng=random.Random(args.seed)
    witnesses=[]
    for i in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        names=tuple(range(n))
        arcs=[e for e in ((u,v) for u in names for v in names if rng.random()<.3)
              for _ in range(rng.randrange(1,4))]
        word=list(range(len(arcs)));rng.shuffle(word)
        row,*_,actor=audit(names,arcs,word,details=True)
        summary=classify(row,actor,arcs,word,work)
        totals['deletions']+=len(word)
        totals['U']+=summary['U']
        totals['distinct']+=summary['distinct']
        totals['maximum_capacity']=max(totals['maximum_capacity'],summary['capacity'])
        totals['nonempty_words']+=summary['U']>0
        if summary['capacity']>1:
            witnesses.append(dict(word_id=i,names=names,arcs=arcs,word=word,summary=summary))
    prior=HERE/'dom_causal_quiet_reset_results.json'
    frozen=json.loads(prior.read_text(encoding='utf-8'))
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    dependencies=tuple(frozen['source_sha256'])+(
        'dom_global_causal_credit.py','dom_closure_decision.py',
        'dom_firstoffer_shadow.py','dom_live_group_attack.py')
    result=dict(rows=rows,synthetic_guards=synthetic,random_words=args.random,
                seed=args.seed,totals=dict(totals),witnesses=witnesses,work=dict(work),
                observer_is_slow=True,observer_linear_space_claim=False,
                producer_changed=False,uniform_capacity_proved=False,
                general_bound_closed=False,
                frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
                source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                               for f in dependencies})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),totals=dict(totals),
                maximum_family_capacity=max(r['summary']['capacity'] for r in rows),
                synthetic_capacities=[r['capacity'] for r in synthetic],
                witnesses=len(witnesses),general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
