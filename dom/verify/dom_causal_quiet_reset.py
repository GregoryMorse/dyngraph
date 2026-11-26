'''SLOW legal quiet-reset attacks; no producer, query oracle or theorem.

Two protected final root paths make the tested head's Gamma and ES level
flat under EVERY ordering of the prescribed deaths. Attack whether a
second causal cycle can return after learned support is withdrawn. A
scoped kept-token proof explains one missing incidence. The general
B=O(Gn) and excess-to-head-travel claims remain UNPROVED.
'''
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import itertools
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
from dom_causal_bicycle import balanced_family,traced_audit,travel_audit
from dom_pseudoforest_charge import charge
from dom_retained_offer import MembershipIndex


def family(tail_followers=3,core_followers=1,drop_head=True):
    assert tail_followers>=0 and core_followers>=0
    _,arcs,word=balanced_family(3)
    deleted=[arcs[t] for t in word]
    arcs.extend([(6,25),(20,25),(15,25),(25,10)])
    # Real initial incidence order, not a caller-chosen live tree.
    arcs.remove((19,10))
    arcs.insert(arcs.index((15,10)),(19,10))
    deleted=(deleted[:9]+[(6,10),(20,10)]+[deleted[9]]+
             [(19,21),(22,20)]+[deleted[10]]+
             ([(15,6)] if drop_head else [])+
             [(19,10),(19,15),(15,10)])
    arcs.extend((15,v) for v in range(26,26+tail_followers))
    arcs.extend((22,v) for v in range(26+tail_followers,
                                    26+tail_followers+core_followers))
    names=tuple(range(26+tail_followers+core_followers))
    assert len(arcs)==65+tail_followers+core_followers
    assert len(deleted)==(19 if drop_head else 18)
    assert len(set(deleted))==len(deleted)
    return names,arcs,[arcs.index(e) for e in deleted]


def protected_path_proof(names,arcs,word):
    '''Uniform finite-graph proof: all subsets/orders of these deaths.'''
    red=[0,1,13,6]
    blue=[0,2,24,7,8,12,5,11,4,3,14,18,19,22,17,21,16,15,25,10,6]
    assert len(set(red))==len(red) and len(set(blue))==len(blue)
    assert set(red)&set(blue)=={0,6}
    deaths={arcs[t] for t in word}
    for path in (red,blue):
        assert all((u,v) in arcs and (u,v) not in deaths for u,v in zip(path,path[1:]))
    # No root neighbor enters 6: even the initial graph has no length-2
    # root-to-head path. The permanent red path has length exactly 3.
    neighbors={v for u,v in arcs if u==0}
    assert 6 not in neighbors and not any((u,6) in arcs for u in neighbors)
    return dict(red=red,blue=blue,internally_disjoint=True,
                survives_every_prescribed_deletion=True,
                head_gamma=0,head_ES_level=3,
                all_orderings_scope=True,not_a_general_input_bound=True)


def run(names,arcs,word,work,persistent=False):
    row,*_,actor=traced_audit(names,arcs,word,persistent)
    assert all(f[6]['gamma']==0 and f[6]['level']==3
               for f in [actor.initial_frame]+actor.frames)
    account=charge(row,work)
    g=actor.owner[arcs.index((13,6))]
    phases=[(e['causal_tail'],e['causal_head']) for e in row['events'] if e['group']==g]
    travel=travel_audit(row,actor,work)
    return dict(n=len(names),m=len(arcs),deletions=len(word),account=account,
                focused_phases=phases,focused_distinct=list(dict.fromkeys(phases)),
                travel_audit=travel,head_flat_checked=True),actor


def learned_guard(work,persistent=False):
    names,arcs,word=family()
    protected=protected_path_proof(names,arcs,word)
    row,actor=run(names,arcs,word,work,persistent)
    assert row['account']['U']==121 and row['account']['B']==0
    assert row['focused_phases']==[(8,10),(8,3),(3,10),
                                   (19,10),(19,10),(15,10),(15,10)]
    middle=word.index(arcs.index((19,15)))
    assert middle==17 and not actor.step_reads[middle]
    before,after=actor.frames[middle-1],actor.frames[middle]
    assert {v:f['tree_parent'] for v,f in before.items()}=={
            v:f['tree_parent'] for v,f in after.items()}
    assert {v:f['gamma'] for v,f in before.items()}=={
            v:f['gamma'] for v,f in after.items()}
    parent={0:None,2*actor.root+1:0}
    for v,f in before.items():
        p=2*actor.index[v]
        parent[p]=2*actor.index[f['tree_parent']]+1
        parent[p+1]=p
    paths=MembershipIndex(parent,work)
    chain=[(0,8,(7,8)),(8,12,(8,12)),(12,5,(12,5)),
           (5,11,(5,11)),(11,4,(11,4)),(4,3,(4,3)),
           (3,14,(3,14)),(14,19,(18,19)),(19,22,(19,22)),
           (22,17,(22,17)),(17,21,(17,21)),(21,16,(21,16)),
           (16,15,(16,15))]
    previous=0
    deaths={arcs[t] for t in word[:middle+1]}
    for q,v,e in chain:
        assert q==previous and before[v]['gamma']==0 and e not in deaths
        if v!=15:
            assert before[v]['driver']==e
        else:
            assert e[1]==15  # the ACTUAL deleted-head seed, not a table
        point=2*actor.index[q]+(1 if q==0 else 0)
        assert paths.on_path(point,2*actor.index[e[0]]+1,2*actor.index[v])
        previous=v
    return dict(persistent=persistent,names=names,arcs=arcs,word=word,
                protected_paths=protected,summary=row,offer_point_chain=chain,
                learned_root_driver=(19,22),absorbed_deletion=(19,15),
                old_tokens_except_genuine_head_seed=True,paths_verified=True,
                scoped_certificate_proved=True,general_transfer_proved=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=100)
    parser.add_argument('--seed',type=int,default=20261106)
    parser.add_argument('--output',type=Path,default=HERE/'dom_causal_quiet_reset_results.json')
    args=parser.parse_args()
    work,totals=Counter(),Counter()
    guards=[learned_guard(work,persistent) for persistent in (False,True)]
    grid=[]
    for pt,pc in itertools.product((1,3,5,7,9),(1,2,3,5)):
        names,arcs,word=family(pt,pc)
        protected_path_proof(names,arcs,word)
        row,_=run(names,arcs,word,work)
        grid.append(dict(tail_followers=pt,core_followers=pc,summary=row))
    witnesses=[]
    # Complete 5! suffix census of the simpler quiet fixture.
    names,arcs,word=balanced_family(3)
    suffix_totals=Counter()
    for suffix in itertools.permutations(word[-5:]):
        shuffled=word[:-5]+list(suffix)
        row,_=run(names,arcs,shuffled,work)
        suffix_totals['words']+=1
        suffix_totals['deletions']+=len(shuffled)
        suffix_totals['U']+=row['account']['U']
        suffix_totals['maximum_B']=max(suffix_totals['maximum_B'],row['account']['B'])
        if row['account']['B']:
            witnesses.append(dict(kind='exhaustive_suffix',names=names,arcs=arcs,
                                  word=shuffled,summary=row))
    assert suffix_totals['words']==120
    rng=random.Random(args.seed)
    names,arcs,word=family()
    protected=protected_path_proof(names,arcs,word)
    for i in range(args.random):
        tail=word[7:];rng.shuffle(tail)
        shuffled=word[:7]+tail
        row,_=run(names,arcs,shuffled,work)
        totals['deletions']+=len(shuffled)
        totals['U']+=row['account']['U']
        totals['B']+=row['account']['B']
        totals['maximum_B']=max(totals['maximum_B'],row['account']['B'])
        totals['head_travel_violations']+=len(row['travel_audit']['gamma_plus_level_violations'])
        if row['account']['B'] or row['travel_audit']['gamma_plus_level_violations']:
            witnesses.append(dict(kind='random_suffix',word_id=i,names=names,
                                  arcs=arcs,word=shuffled,summary=row))
    prior=HERE/'dom_causal_bicycle_results.json'
    frozen=json.loads(prior.read_text(encoding='utf-8'))
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    dependencies=tuple(frozen['source_sha256'])+('dom_causal_quiet_reset.py',)
    result=dict(guards=guards,grid=grid,seed=args.seed,words=args.random,
                totals=dict(totals),exhaustive_suffix_totals=dict(suffix_totals),
                protected_paths=protected,witnesses=witnesses,work=dict(work),
                producer_changed=False,observer_is_slow=True,
                observer_linear_space_claim=False,head_travel_transfer_proved=False,
                general_bound_closed=False,
                frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
                source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                               for f in dependencies})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,totals=dict(totals),
                         exhaustive_suffix_totals=dict(suffix_totals),
                         witnesses=len(witnesses),general_bound_closed=False,
                         output=str(args.output))))


if __name__=='__main__':
    main()
