'''SLOW legal two-cycle guard and post-answer head-travel charge audit.

The native producer and its decisions are unchanged. A genuine two-era
word refutes the universal B=0/pseudoforest candidate. It does NOT refute
B=O(Gn). Head-travel credits are independently bounded; the proposed
excess-to-travel transfer remains UNPROVED, even when finite checks pass.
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
import dom_causal_incidence_audit as incidence
from dom_causal_charge_guard import cycle_seed
from dom_persistent_root_packet import ObservedPersistent
from dom_pseudoforest_charge import basis,charge


def family():
    '''Actual input order and actual deletions; no caller-supplied wave state.'''
    _,base,word=cycle_seed()
    mapping={0:1,1:13,2:14,3:15,4:16,5:17,6:6,7:18,
             8:19,9:20,10:10,11:21,12:22}
    arcs=base[:]
    arcs.insert(arcs.index((7,6)),(13,6))
    arcs.append((6,19))
    arcs=list(dict.fromkeys(arcs+[(mapping[u],mapping[v]) for u,v in base]))
    deleted=([(6,19)]+[base[t] for t in word]+
             [(3,6),(1,6),(9,10),(18,6),
              (19,10),(19,21),(19,15),(22,20),(15,10)])
    assert len(arcs)==57 and len(deleted)==16
    assert len(set(deleted))==len(deleted)
    return tuple(range(23)),arcs,[arcs.index(e) for e in deleted]


def composed_family(eras,watchers=0):
    '''Legal nested-source extension; no all-parameter work law is claimed.'''
    assert eras>=2 and watchers>=0
    _,base,_=cycle_seed()
    maps=[dict(zip(range(13),range(13)))]
    for i in range(1,eras):
        mapping={0:maps[-1][1],6:6,10:10}
        for j,v in enumerate((1,2,3,4,5,7,8,9,11,12)):
            mapping[v]=13+10*(i-1)+j
        maps.append(mapping)
    n=13+10*(eras-1)
    arcs=base[:]
    # The last A record stays an early failed candidate in every era.
    arcs.insert(arcs.index((7,6)),(maps[-1][1],6))
    arcs.extend((6,mapping[8]) for mapping in maps[1:])
    arcs=list(dict.fromkeys(arcs+[(mapping[u],mapping[v])
                                for mapping in maps[1:] for u,v in base]))
    extra=[e for v in range(n,n+watchers) for e in ((maps[-1][1],v),(v,6))]
    where=arcs.index((7,6))
    arcs[where:where]=extra
    deleted=[(6,mapping[8]) for mapping in maps[1:]]+[(7,6)]
    for i,mapping in enumerate(maps):
        deleted.extend((mapping[u],mapping[v]) for u,v in
                       ((8,10),(8,11),(8,3),(12,9),(3,10)))
        if i+1<eras:
            deleted.extend([(mapping[3],6),(mapping[1],6),
                            (mapping[9],10),(maps[i+1][7],6)])
    assert len(arcs)==28*eras+1+2*watchers
    assert len(deleted)==10*eras-4
    return tuple(range(n+watchers)),arcs,[arcs.index(e) for e in deleted]


def balanced_family(entrance):
    '''Balance old/new head parents; add a real, initially hidden route.'''
    _,arcs,word=family()
    replacement={(1,4):(23,4),(1,6):(23,6),(1,9):(23,9),(2,7):(24,7)}
    deleted=[replacement.get(arcs[t],arcs[t]) for t in word]
    arcs=[replacement.get(e,e) for e in arcs]
    arcs.extend([(1,23),(2,24),(entrance,14),(6,14)])
    return tuple(range(25)),arcs,[arcs.index(e) for e in deleted]


def frame(actor):
    '''Read-only producer-state observer. Never used to select a repair.'''
    heads={}
    for v,name in actor.names.items():
        p=2*v
        if v==actor.root or p not in actor.gamma:
            continue
        _,_,_,tag=actor.driver[p]
        heads[name]=dict(gamma=actor.gamma[p],level=actor.es.distance[v],
                         tree_parent=actor.names[actor.es.parent[v]],
                         driver=(actor.names[actor.arcs[tag[1]][0]],
                                 actor.names[actor.arcs[tag[1]][1]])
                                if tag[0]=='arc' else tag,
                         witness=actor.gparent[p])
    return heads


def traced_audit(names,arcs,word,persistent=False):
    previous=incidence.ObservedHeadTarget
    parent=ObservedPersistent if persistent else previous

    class Traced(parent):
        def __init__(self,*args,**kwargs):
            super().__init__(*args,**kwargs)
            self.initial_frame=frame(self)
            self.frames=[]
            self.step_reads=[]

        def delete(self,token):
            super().delete(token)
            self.frames.append(frame(self))
            self.step_reads.append(tuple(self.observed_reads))

    incidence.ObservedHeadTarget=Traced
    try:
        return incidence.audit(names,arcs,word,details=True)
    finally:
        incidence.ObservedHeadTarget=previous


def travel_audit(row,actor,work):
    '''Test an OPEN prefix inequality; retain refutations, never assert it.'''
    histories=defaultdict(list)
    seen=defaultdict(set)
    result=dict(excess_prefixes=0,gamma_only_violations=[],
                gamma_plus_level_violations=[],excess_events=[])
    gamma_funded=level_funded=0
    for members in actor.members:
        b=actor.names[actor.arcs[members[0]][1]]
        initial=actor.initial_frame.get(b)
        if initial is None:
            continue
        finite=[f[b] for f in actor.frames if b in f]
        gamma_funded+=max([initial['gamma']]+[f['gamma'] for f in finite])-initial['gamma']
        level_funded+=max([initial['level']]+[f['level'] for f in finite])-initial['level']
    assert gamma_funded<=row['groups']*row['n']
    assert level_funded<=row['groups']*row['n']
    result.update(gamma_funded=gamma_funded,level_funded=level_funded,
                  credit_mass_bound_proved=True,excess_transfer_proved=False)
    for event in row['events']:
        g,b,step=event['group'],event['head'],event['step']
        pair=event['causal_tail'],event['causal_head']
        if pair in seen[g]:
            continue
        seen[g].add(pair)
        histories[g].append(pair)
        excess=basis(histories[g],work)['excess']
        if not excess:
            continue
        result['excess_prefixes']+=1
        initial,current=actor.initial_frame[b],actor.frames[step][b]
        gamma=current['gamma']-initial['gamma']
        level=current['level']-initial['level']
        assert gamma>=0 and level>=0
        record=dict(group=g,head=b,step=step,B=excess,
                    gamma_travel=gamma,level_travel=level,pairs=histories[g][:])
        result['excess_events'].append(record)
        if excess>gamma:
            result['gamma_only_violations'].append(record)
        if excess>gamma+level:
            result['gamma_plus_level_violations'].append(record)
    return result


def guard(work,persistent=False):
    names,arcs,word=family()
    row,*_,actor=traced_audit(names,arcs,word,persistent)
    account=charge(row,work)
    g=actor.owner[arcs.index((13,6))]
    events=[e for e in row['events'] if e['group']==g]
    pairs=[(e['causal_tail'],e['causal_head']) for e in events]
    assert row['U']==99 and account['B']==1
    assert [e['step'] for e in events]==[2,4,6,11,13,15]
    assert pairs==[(8,10),(8,3),(3,10),(19,10),(19,15),(15,10)]
    assert all(e['selected_tail']==10 for e in events)
    offender=account['offenders'][0]
    assert len(account['offenders'])==1 and offender['group']==g
    assert offender['components']==[dict(vertices=5,edges=6,independent_cycles=2)]
    assert offender['first_excess_cut']['internal']==6
    assert offender['first_excess_cut']['capacity_mass']==5
    head=[actor.initial_frame[6]]+[f[6] for f in actor.frames]
    assert [f['gamma'] for f in head]==[0]*8+[1]*9
    assert [f['level'] for f in head]==[2]*9+[3]*8
    for e in events:
        step=e['step']
        assert head[step]['gamma']==head[step+1]['gamma']
        assert head[step]['level']==head[step+1]['level']
    travel=travel_audit(row,actor,work)
    assert not travel['gamma_only_violations']
    return dict(persistent=persistent,names=names,arcs=arcs,word=word,
                deleted_edges=[arcs[t] for t in word],tested_arc=(13,6),
                events=events,initial_frame=actor.initial_frame,frames=actor.frames,
                account=account,travel_audit=travel,
                universal_pseudoforest_refuted=True,general_bound_refuted=False,
                head_travel_transfer_proved=False,native_post_answer_checks=True)


def balanced_guard(work,entrance,persistent=False):
    names,arcs,word=balanced_family(entrance)
    row,*_,actor=traced_audit(names,arcs,word,persistent)
    account=charge(row,work)
    g=actor.owner[arcs.index((13,6))]
    pairs=[(e['causal_tail'],e['causal_head']) for e in row['events'] if e['group']==g]
    frames=[actor.initial_frame]+actor.frames
    assert all(f[6]['level']==3 for f in frames)
    if entrance==3:
        assert all(f[6]['gamma']==0 for f in frames)
        assert row['U']==(108 if persistent else 110) and account['B']==0
        assert pairs==[(8,10),(8,3),(3,10),(19,15),(15,10)]
        assert not actor.step_reads[11]
        # The deleted 19->10 is not a primary-tree token. Construct, only
        # AFTER answers, the exact old-value proof already available in K.
        from dom_retained_offer import MembershipIndex
        before,after=actor.frames[10],actor.frames[11]
        assert {v:f['tree_parent'] for v,f in before.items()}=={
                v:f['tree_parent'] for v,f in after.items()}
        assert {v:f['gamma'] for v,f in before.items()}=={
                v:f['gamma'] for v,f in after.items()}
        parent={0:None,2*actor.root+1:0}
        for v,f in before.items():
            p=2*actor.index[v]
            parent[p]=2*actor.index[f['tree_parent']]+1
            parent[p+1]=p
        membership=MembershipIndex(parent,work)
        chain=[(0,8,(7,8)),(8,12,(8,12)),(12,5,(12,5)),
               (5,11,(5,11)),(11,4,(11,4)),(4,3,(4,3)),
               (3,14,(3,14)),(14,19,(18,19)),(19,21,(19,21)),
               (21,16,(21,16)),(16,15,(16,15)),(15,10,(15,10)),
               (10,6,(10,6))]
        previous=0
        deleted={arcs[t] for t in word[:12]}
        for q,v,e in chain:
            assert q==previous and before[v]['gamma']==0 and e not in deleted
            if v!=10:
                assert before[v]['driver']==e  # retained original token
            else:
                assert e[1]==10  # genuine deleted-head seed, not an oracle
            point=2*actor.index[q]+(1 if q==0 else 0)
            assert membership.on_path(point,2*actor.index[e[0]]+1,2*actor.index[v])
            previous=v
        scoped_proof=dict(chain=chain,root_label=0,target_label=0,
                          old_token_except_deleted_head_seed=True,
                          paths_verified=True,absorbed_edge=(19,10),
                          ordinary_star_reads_at_absorbed_edge=0,
                          general_transfer_proved=False)
    else:
        assert entrance==9
        assert [f[6]['gamma'] for f in frames]==[0]*8+[1]*9
        assert row['U']==91 and account['B']==1
        assert pairs==[(8,10),(8,3),(3,10),(19,10),(19,15),(15,10)]
        scoped_proof=None
    return dict(entrance=entrance,persistent=persistent,names=names,arcs=arcs,
                word=word,account=account,travel_audit=travel_audit(row,actor,work),
                focused_pairs=pairs,scoped_absorption_proof=scoped_proof,
                finite_guard_only=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=200)
    parser.add_argument('--mutations',type=int,default=80)
    parser.add_argument('--max-n',type=int,default=20)
    parser.add_argument('--seed',type=int,default=20261104)
    parser.add_argument('--output',type=Path,default=HERE/'dom_causal_bicycle_results.json')
    args=parser.parse_args()
    work,totals=Counter(),Counter()
    guards=[guard(work,persistent) for persistent in (False,True)]
    balanced=[balanced_guard(work,entrance,persistent)
              for entrance in (3,9) for persistent in (False,True)]
    rows=[]
    for eras,watchers in ([(k,h) for k in (2,3,4,6,8) for h in (0,3)]+
                          [(2,h) for h in (1,8,16)]):
        names,arcs,word=composed_family(eras,watchers)
        if (eras,watchers)==(2,0):
            assert (names,arcs,word)==family()
        row,*_,actor=traced_audit(names,arcs,word)
        account=charge(row,work)
        travel=travel_audit(row,actor,work)
        rows.append(dict(eras=eras,watchers=watchers,n=len(names),m=len(arcs),
                         deletions=len(word),account=account,travel_audit=travel,
                         finite_row_only=True))
    rng=random.Random(args.seed)
    witnesses=[]
    mutation_totals=Counter()
    mutation_witnesses=[]
    from dom_cycle_composition import permute_input
    for i in range(args.mutations):
        names,arcs,word=composed_family(2+i%3,i%4)
        deleted=[arcs[t] for t in word]
        names,arcs=permute_input(names,arcs,rng,work)
        word=[arcs.index(e) for e in deleted]
        row,*_,actor=traced_audit(names,arcs,word)
        account=charge(row,work)
        travel=travel_audit(row,actor,work)
        mutation_totals['deletions']+=len(word)
        mutation_totals['U']+=row['U']
        mutation_totals['B']+=account['B']
        mutation_totals['excess_prefixes']+=travel['excess_prefixes']
        for key in ('gamma_only_violations','gamma_plus_level_violations'):
            mutation_totals[key]+=len(travel[key])
        if account['B'] or travel['gamma_plus_level_violations']:
            mutation_witnesses.append(dict(word_id=i,names=names,arcs=arcs,word=word,
                                            account=account,travel_audit=travel))
    for i in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        names=tuple(range(n))
        arcs=[e for e in ((u,v) for u in names for v in names if rng.random()<.3)
              for _ in range(rng.randrange(1,4))]
        word=list(range(len(arcs)));rng.shuffle(word)
        row,*_,actor=traced_audit(names,arcs,word)
        account=charge(row,work)
        travel=travel_audit(row,actor,work)
        totals.update({k:v for k,v in account.items() if isinstance(v,int)})
        totals['deletions']+=len(word)
        totals['excess_prefixes']+=travel['excess_prefixes']
        for key in ('gamma_only_violations','gamma_plus_level_violations'):
            totals[key]+=len(travel[key])
        if account['B'] or travel['gamma_plus_level_violations']:
            witnesses.append(dict(word_id=i,names=names,arcs=arcs,word=word,
                                  account=account,travel_audit=travel))
    dependencies=('dom_causal_bicycle.py','dom_pseudoforest_charge.py',
                  'dom_causal_charge_guard.py','dom_causal_orientation.py',
                  'dom_causal_incidence_audit.py','dom_persistent_root_packet.py',
                  'dom_cycle_composition.py',
                  'dom_head_target_packet.py','dom_stable_certificate_packet.py',
                  'dom_sparse_support_packet.py','dom_support_mass_packet.py',
                  'dom_live_group_packet.py','dom_retained_packet.py',
                  'dom_retained_offer.py','dom_overlap_wave.py',
                  'dom_overlap_potential.py','dom_cached_failure.py',
                  'dom_frontier_wave.py')
    result=dict(guards=guards,balanced=balanced,rows=rows,
                seed=args.seed,words=args.random,totals=dict(totals),
                witnesses=witnesses,work=dict(work),observer_is_slow=True,
                mutations=args.mutations,mutation_totals=dict(mutation_totals),
                mutation_witnesses=mutation_witnesses,
                observer_linear_space_claim=False,producer_changed=False,
                universal_pseudoforest_refuted=True,head_travel_transfer_proved=False,
                general_bound_closed=False,
                source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                               for f in dependencies})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,totals=dict(totals),
                         mutations=args.mutations,mutation_totals=dict(mutation_totals),
                         universal_pseudoforest_refuted=True,general_bound_closed=False,
                         output=str(args.output))))


if __name__=='__main__':
    main()
