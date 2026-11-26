'''Slow legal same-level PRIMARY-rotation attack; never a producer feed.

One moving target subtree, a stable dense tail/head fan, and successive
late source entries. Unlike a protected blue-star arena, the fan tails
have a non-root dominator. Exact answers and actual residual identities
are checked only AFTER each native deletion. No global bound is claimed.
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
from dom_target_union_audit import ObservedUnion,census
from dom_union_credit_attack import native_R
from dom_frontier_wave import NoOracle
from dom_retained_packet import checker,support_checker
from dom_live_group_packet import catalog_checker
import dom_residual_endpoint_charge as endpoint


def family(s,T,H):
    assert s>=1 and T>=1 and H>=1
    # Identifier order puts fan interiors before the next source entry.
    fan=tuple(range(4,4+H))
    cores=(3,)+tuple(range(4+H,5+H+s))
    x=5+H+s
    tails=tuple(range(x+1,x+1+T))
    backup=tuple(range(x+1+T,x+2+T+s))
    ns=tuple(range(x+2+T+s))
    assert len(cores)==s+2 and len(backup)==s+1
    aa=[(0,1),(0,2)]
    aa += [(1,v) for v in cores+fan]
    aa += [(v,x) for v in cores]
    aa += [(x,v) for v in tails]
    aa += list(zip(cores,backup))
    # These tags precede the late entry tags in the canonical wave.
    aa += [(tails[0],v) for v in cores]
    aa += [(u,b) for u in tails for b in fan]
    aa += [(2,cores[0])]
    aa += list(zip(backup,cores[1:]))
    ww=[aa.index((v,x)) for v in cores[:s]]
    protected=set(range(len(aa)))-set(ww)
    assert len(ns)==2*s+7+T+H
    assert len(aa)==5*s+11+T+H+T*H
    assert len(set(aa))==len(aa)
    return ns,aa,ww,dict(cores=cores,fan=fan,target=x,tails=tails,
        backup=backup,protected=sorted(protected))


def signature(actor,v):
    p=2*actor.index[v];q=actor.gparent[p];driver=actor.driver[p]
    tag=driver[3]
    return dict(point=q,predecessor_name=None if q==0 else actor.names[q//2],
        predecessor_side='source' if q==0 else 'out' if q%2 else 'in',
        tag=tag,arc=None if tag[0]!='arc' else
            tuple(actor.names[u] for u in actor.arcs[tag[1]]))


def nested_family(E,K,T,H):
    '''Reuse the same cores and fan after genuine nested-target label rises.'''
    assert min(E,K,T,H)>=1
    fan=tuple(range(4,4+H))
    cores=(3,)+tuple(range(4+H,5+H+K))
    targets=tuple(range(5+H+K,5+H+K+E))
    tails=tuple(range(targets[-1]+1,targets[-1]+1+T))
    backup=tuple(range(tails[-1]+1,tails[-1]+2+K))
    ns=tuple(range(backup[-1]+1))
    aa=[(0,1),(0,2)]+[(1,v) for v in cores+fan]
    aa += [(u,b) for b in targets for u in cores]
    aa += [(targets[0],v) for v in tails]
    aa += list(zip(cores,backup))
    aa += list(zip(targets[1:],targets))
    aa += [(tails[0],v) for v in cores]
    aa += [(u,b) for u in tails for b in fan]
    aa += [(2,cores[0])]+list(zip(backup,cores[1:]))
    ww=[aa.index((u,b)) for b in targets[:-1] for u in cores]
    ww += [aa.index((u,targets[-1])) for u in cores[:K]]
    assert len(ns)==2*K+E+T+H+6
    assert len(aa)==(K+2)*E+4*K+E+T+H+T*H+8
    assert len(set(aa))==len(aa)
    return ns,aa,ww,dict(cores=cores,fan=fan,target=targets[0],
        targets=targets,tails=tails,backup=backup,flat=False,
        protected=sorted(set(range(len(aa)))-set(ww)))


def rotor_state_check(actor,meta,phase):
    '''Assert the induction's exact native state; never guide a repair.'''
    cores,fan,tails=meta['cores'],meta['fan'],meta['tails']
    x=meta.get('targets',(meta['target'],))[-1]
    assert actor.es.parent[actor.index[x]]==actor.index[cores[phase]]
    for i,v in enumerate(cores):
        sig=signature(actor,v)
        if i==0:
            arc=(2,cores[0]);q=0;side='out'
        elif i<=phase:
            arc=(meta['backup'][i-1],v);q=cores[i-1];side='in'
        else:
            arc=(tails[0],v);q=cores[phase];side='in'
        assert sig['arc']==arc,(i,sig,arc)
        assert (sig['predecessor_name'],sig['predecessor_side'])==(q,side)
    for v in fan+(x,):
        sig=signature(actor,v)
        arc=(tails[0],v) if v in fan else (cores[phase+1],x)
        assert sig['arc']==arc,(v,sig,arc)
        assert (sig['predecessor_name'],sig['predecessor_side'])==(
            cores[phase],'in')


def initial_ancestor(initial,ancestor,v):
    '''Slow observer-only original dominator-chain membership.'''
    while v is not None:
        if v==ancestor:
            return True
        v=initial.get(v)
    return False


def validate(ns,aa,ww,meta,work,trace=False):
    traps=Counter()
    with NoOracle(traps):
        actor=ObservedUnion(ns,aa)
    initial=(dict(actor.d),dict(actor.gamma),dict(actor.es.distance))
    if meta is not None:
        # Stated graph invariant, not a from-scratch oracle field.
        expected={0:None,1:0,2:0}
        expected.update({v:0 for v in meta['cores']+meta['fan']+
            meta.get('targets',(meta['target'],))})
        expected.update({v:meta['target'] for v in meta['tails']})
        expected.update(dict(zip(meta['backup'],meta['cores'])))
        assert {actor.names[v]:None if p is None else actor.names[p]
            for v,p in actor.d.items()}==expected
    pairs=set();steps=[];shifts=0;primary_steps=[];chain_credit={}
    chain_pairs=set()
    for step,t in enumerate(ww):
        old_parent=dict(actor.es.parent)
        x,y=actor.arcs[t]
        primary_steps.append(actor.es.parent_token.get(y)==t)
        if meta is not None and meta.get('contract',True):
            if 'targets' not in meta:
                rotor_state_check(actor,meta,step)
            else:
                prefix=(len(meta['targets'])-1)*len(meta['cores'])
                if step>=prefix:
                    rotor_state_check(actor,meta,step-prefix)
        gs=native_R(actor,t,traps,work)
        pairs.update((g,actor.owner[t]) for g in gs)
        if meta is not None and meta.get('flat',True):
            assert (actor.d,actor.gamma,actor.es.distance)==initial
        elif meta is not None:
            for v in (0,1,2)+meta['cores']+meta['fan']+meta['backup']:
                u=actor.index[v]
                assert actor.d[u]==initial[0][u]
                assert actor.es.distance[u]==initial[2][u]
                if u!=actor.root:
                    assert actor.gamma[2*u]==initial[1][2*u]
        checker(actor);support_checker(actor);catalog_checker(actor)
        shifts+=sum(old_parent[v]!=actor.es.parent[v] for v in old_parent)
        reads=Counter(actor.names[h] for h,g in actor.observed_reads)
        fan_R=0 if meta is None else sum(
            actor.names[actor.arcs[actor.members[g][0]][1]]
            in meta['fan'] for g in gs)
        for g in gs:
            u,b=actor.arcs[actor.members[g][0]]
            if primary_steps[-1] and initial_ancestor(initial[0],y,u):
                credit=(g,x);cause=actor.owner[t]
                assert credit not in chain_credit or chain_credit[credit]==cause
                chain_credit[credit]=cause;chain_pairs.add((g,cause))
        target_parent=None
        if meta is not None:
            target_parent=actor.names[actor.es.parent[actor.index[meta['target']]]]
        row=dict(step=step,deleted=aa[t],R=len(gs),fan_R=fan_R,
            star_input=len(actor.observed_reads),reads=sorted(reads.items()),
            target_parent=target_parent)
        if trace and meta is not None:
            row['drivers']={v:signature(actor,v) for v in
                meta['cores']+meta['fan']+(meta['target'],)}
        steps.append(row)
        work['independently_checked_deletions']+=1
    saved=endpoint.classify;replayed=set();chain_reads=0
    def capture(row,state,arcs,word,observer_work):
        nonlocal chain_reads
        replayed.update((e['group'],state.owner[word[e['step']]])
            for e in row['events'])
        for e in row['events']:
            t=word[e['step']];u,b=state.arcs[state.members[e['group']][0]]
            y=state.arcs[t][1]
            if primary_steps[e['step']] and initial_ancestor(initial[0],y,u):
                chain_reads+=1
                assert (e['group'],state.owner[t]) in chain_pairs
        return saved(row,state,arcs,word,observer_work)
    endpoint.classify=capture
    try:
        account=census(ns,aa,ww,work)
    finally:
        endpoint.classify=saved
    assert pairs==replayed
    assert traps['live_oracle_calls']==0
    assert len(chain_credit)==len(chain_pairs)<=len(actor.members)*len(ns)
    assert chain_reads<=4*len(chain_credit)
    return dict(summary=account,steps=steps,primary_parent_changes=shifts,
        initial_chain_distinct=len(chain_pairs),initial_chain_reads=chain_reads,
        R_other=account['counts'].get('R',0)-chain_reads,
        initial_chain_credit_collisions=0,live_oracle_calls=0)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--trace',action='store_true')
    p.add_argument('--random',type=int,default=100)
    p.add_argument('--seed',type=int,default=20261114)
    p.add_argument('--output',type=Path,default=HERE/'dom_primary_rotor_attack_results.json')
    args=p.parse_args();work=Counter();rows=[];totals=Counter()
    for s,T,H in ((1,1,1),(2,2,2),(4,4,4),(8,8,8),(16,16,16),
            (4,12,3),(4,3,12),(12,4,3),(3,4,12)):
        ns,aa,ww,meta=family(s,T,H)
        result=validate(ns,aa,ww,meta,work,args.trace)
        assert result['summary']['counts']=={'primary':s*(H+1),'R':s*(T*H+2)}
        assert result['initial_chain_reads']==s*(T*H+1)
        assert result['R_other']==s
        assert result['primary_parent_changes']==s
        for i,r in enumerate(result['steps']):
            assert (r['R'],r['fan_R'],r['star_input'])==(
                T*H+2,T*H,T*H+H+s-i+4)
        rows.append(dict(s=s,T=T,H=H,names=ns,arcs=aa,word=ww,
            meta=meta,result=result))
        print(json.dumps(dict(s=s,T=T,H=H,R=result['summary']['counts'],
            steps=[(r['R'],r['fan_R'],r['star_input']) for r in result['steps']],
            shifts=result['primary_parent_changes'],
            capacity=result['summary']['matching']['capacity'])),flush=True)
    for E,K,T,H in ((2,2,2,2),(3,3,3,3),(4,4,4,4),(6,6,6,6),
            (8,8,8,8),(3,6,2,8),(6,3,8,2)):
        ns,aa,ww,meta=nested_family(E,K,T,H)
        result=validate(ns,aa,ww,meta,work,args.trace)
        assert result['summary']['counts']=={'primary':K*(H+1),'R':K*(T*H+2)}
        prefix=(E-1)*(K+2)
        assert all(r['R']==0 for r in result['steps'][:prefix])
        expected_chain=K*(T*H+1) if E==1 else 0
        assert result['initial_chain_reads']==expected_chain
        assert result['R_other']==K*(T*H+2)-expected_chain
        for i,r in enumerate(result['steps'][prefix:]):
            assert (r['R'],r['fan_R'],r['star_input'])==(
                T*H+2,T*H,T*H+H+K-i+4)
        rows.append(dict(kind='nested',E=E,K=K,T=T,H=H,names=ns,
            arcs=aa,word=ww,meta=meta,result=result))
        print(json.dumps(dict(E=E,K=K,T=T,H=H,
            R=result['summary']['counts'],
            steps=[(r['R'],r['fan_R'],r['star_input']) for r in result['steps']],
            shifts=result['primary_parent_changes'],
            capacity=result['summary']['matching']['capacity'])),flush=True)
    rng=random.Random(args.seed)
    for i in range(args.random):
        n=rng.randrange(2,17);ns=tuple(range(n))
        aa=[e for e in ((u,v) for u in ns for v in ns if rng.random()<.3)
            for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)));rng.shuffle(ww)
        result=validate(ns,aa,ww,None,work)
        totals['words']+=1;totals['deletions']+=len(ww)
        totals.update(result['summary']['counts'])
        for key in ('initial_chain_reads','initial_chain_distinct','R_other'):
            totals[key]+=result[key]
        cap=result['summary']['matching']['capacity']
        totals['maximum_capacity']=max(totals['maximum_capacity'],cap)
        if cap>1:
            rows.append(dict(kind='random_Hall_cut',word_id=i,
                names=ns,arcs=aa,word=ww,result=result))
    prior=HERE/'dom_union_credit_attack_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_primary_rotor_attack.py',)
    result=dict(rows=rows,work=dict(work),random_totals=dict(totals),
        random_words=args.random,seed=args.seed,producer_changed=False,
        initial_chain_primary_charge_proved=True,
        parent_rotor_law_proved=True,nested_rotor_collapse_proved=True,
        proofs_mechanically_certified=False,
        uniform_capacity_proved=False,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),work=dict(work),
        random_totals=dict(totals),
        general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
