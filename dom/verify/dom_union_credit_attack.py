'''SLOW legal attack on the global mixed-credit premise of TargetUnion.

One protected blue star and an independent red tree prove ALL labels and
levels flat for every legal word. Secret protection is input-generation
data ONLY; no production method reads it. Offline clone trials select a
genuine deletion word, then independent replay fixes/checks every answer.
No finite capacity result closes the universal theorem.
'''
from __future__ import annotations

import argparse
from collections import Counter,defaultdict
import copy
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
from dom_target_union_audit import ObservedUnion,census
from dom_frontier_wave import NoOracle
from dom_retained_packet import checker,support_checker
from dom_live_group_packet import catalog_checker
from dom_causal_orientation import protected_family
from dom_firstoffer_shadow import family as shadow
import dom_residual_endpoint_charge as endpoint


def gated_family(n,early_order=None):
    '''Two known independent trees; the second enters a late foreign head.

    Protected blue tree: 0->2->all model vertices. Protected red tree:
    0->1->z->w->gate->other model vertices as a chain. Initial extra
    1->gate is unprotected and selected before the late protected entry.
    Pruning z's other matrix exits does not touch either protected tree.
    '''
    assert n>=8
    ns=tuple(range(n));model=tuple(range(3,n))
    gate,w,z=model[0],model[-2],model[-1]
    aa=[(0,1),(0,2)]+[(2,v) for v in model]+[(1,gate),(1,z)]
    aa +=[(u,v) for u in model for v in model if u!=v]
    early=tuple(v for v in model if v not in (z,w,gate))
    if early_order is not None:
        assert sorted(early_order)==list(early)
        early=tuple(early_order)
    red=(1,z,w,gate)+early
    protected={aa.index(e) for e in [(0,1),(0,2)]+[(2,v) for v in model]
        +list(zip(red,red[1:]))}
    prefix=[aa.index((z,v)) for v in model if v not in (z,w)]
    prefix.append(aa.index((1,gate)))
    assert not set(prefix)&protected
    return ns,aa,protected,prefix


def fragility(state,protected):
    '''Adversary-only ordinary red-graph cut pressure, NOT a producer feed.

    In this blue-star arena, a model zero-label offer has proper predecessor
    IN(tail); red vertex 1 gives ROOT-OUT, blue 2 has no proper zero point.
    Prefer preparations removing alternate entries to a selected head,
    weighted by its unsupported subtree's live incoming volume.
    '''
    children={v:[] for v in state.gamma}
    for v,q in state.gparent.items():
        if q is not None:
            children[q].append(v)
    tin={};tout={};clock=0;stack=[(0,False)];order=[]
    while stack:
        v,closed=stack.pop()
        if closed:
            tout[v]=clock
        else:
            tin[v]=clock;clock+=1;order.append(v)
            stack.append((v,True));stack.extend((c,False) for c in children[v])
    weight={v:0 for v in state.gamma}
    for t,(u,b) in enumerate(state.arcs):
        if state.es.active[t] and 2*b in weight and state.gamma[2*b]==0:
            weight[2*b]+=1
    for v in reversed(order):
        q=state.gparent.get(v)
        if q is not None:
            weight[q]+=weight[v]
    best=0
    for b in state.vertices:
        v=2*b
        if v not in state.gamma or state.gamma[v]!=0:
            continue
        tag=state.driver[v][3]
        if tag[0]!='arc' or tag[1] in protected:
            continue
        exterior=0
        for t in state.es.ins[b]:
            if not state.es.active[t] or t==tag[1]:
                continue
            u,_=state.arcs[t]
            if u==b or state.names[u]==2:
                continue
            q=2*state.root+1 if state.names[u] in (0,1) else 2*u
            if not tin[v]<=tin[q]<tout[v]:
                exterior+=1
        best=max(best,weight[v]/(exterior+1))
    return best


def native_R(state,t,traps,work):
    old_gamma=dict(state.gamma);old_driver=dict(state.driver)
    old_distance=dict(state.es.distance)
    x,y=state.arcs[t]
    last=state.group_count[state.owner[t]]==1
    with NoOracle(traps):
        state.delete(t)
    residual=set()
    head_kind={}
    for h,g in state.observed_reads:
        if h not in head_kind:
            p=2*h;old_u=old_driver[p][0]//2
            v=old_u
            while v is not None and v!=h:
                v=state.d.get(v)
            lost=2*old_u+1 not in state.gamma
            head_kind[h]=(state.gamma[p]>old_gamma[p] or
                (last and h==y) or lost or v==h or
                state.es.distance[h]>old_distance[h])
        if head_kind[h]:
            continue
        u,b=state.arcs[state.members[g][0]]
        primary=state.es.parent_token.get(b)
        v=u
        while v is not None and v!=b:
            v=state.d.get(v)
        terminal=u not in state.d or v==b
        rising=(u!=state.root and u in state.d and
            state.gamma[2*u]>old_gamma[2*u])
        if (primary is not None and state.owner[primary]==g) or terminal or rising:
            continue
        if state.es.distance[u]>old_distance[u]:
            continue
        residual.add(g)
    work['offline_trial_deletions']+=1
    return residual


def greedy(ns,aa,protected,seed,steps,work,prefix=()):
    '''Adversary-only full native clones, never an affected-set feed.'''
    rng=random.Random(seed);traps=Counter()
    with NoOracle(traps):
        state=ObservedUnion(ns,aa)
    initial=(dict(state.d),dict(state.gamma),state.es.tree)
    causes=defaultdict(set);word=[]
    for t in prefix:
        gs=native_R(state,t,traps,work)
        for g in gs:
            causes[g].add(state.owner[t])
        word.append(t)
    for _ in range(steps):
        candidates=[t for t in range(len(aa))
            if state.es.active[t] and t not in protected]
        if not candidates:
            break
        best=None
        for t in candidates:
            trial=copy.deepcopy(state)
            work['cloned_native_states']+=1
            gs=native_R(trial,t,traps,work)
            assert (trial.d,trial.gamma,trial.es.tree)==initial
            d=state.owner[t]
            # Favor new global incidences and repeated pressure on the SAME
            # tested rows. The history is never available to the producer.
            score=(len(gs),fragility(trial,protected),
                sum(len(causes[g]) for g in gs),rng.random())
            if best is None or score>best[0]:
                best=(score,t,trial,gs)
        _,t,state,gs=best
        for g in gs:
            causes[g].add(state.owner[t])
        word.append(t)
    # Include remaining preparatory/non-certificate deletions as well.
    suffix=[t for t in range(len(aa)) if state.es.active[t] and t not in protected]
    rng.shuffle(suffix);word+=suffix
    assert traps['live_oracle_calls']==0
    return word,dict(greedy_steps=min(steps,len(word)-len(prefix)),
        trial_distinct=sum(map(len,causes.values())),all_live_candidates=True)


def ordered_spine_check(actor):
    '''Independent asserted proof invariant, never a production decision.'''
    n=len(actor.vertices);gate,w,z=3,n-2,n-1
    for u,b,q in ((1,z,2*actor.root+1),(z,w,2*actor.index[z]),
            (w,gate,2*actor.index[w])):
        v=2*actor.index[b];driver=actor.driver[v]
        assert actor.gparent[v]==q and driver[3][0]=='arc'
        tail,head=actor.arcs[driver[3][1]]
        assert (actor.names[tail],actor.names[head])==(u,b)
    for b in range(4,n-2):
        v=2*actor.index[b];driver=actor.driver[v]
        assert driver[3][0]=='arc'
        tail,head=actor.arcs[driver[3][1]]
        u=actor.names[tail]
        assert actor.names[head]==b and actor.gparent[v]==2*tail
        assert u in (gate,w) or 4<=u<b


def validate_word(ns,aa,ww,work,protected=None,ordered_prefix=None):
    traps=Counter()
    with NoOracle(traps):
        actor=ObservedUnion(ns,aa)
    initial=(dict(actor.d),dict(actor.gamma),actor.es.tree)
    trial_pairs=set()
    for step,t in enumerate(ww):
        if protected is not None:
            assert t not in protected
        before=actor.work['catalog_live_group_yields']
        gs=native_R(actor,t,traps,work)
        trial_pairs.update((g,actor.owner[t]) for g in gs)
        assert (actor.d,actor.gamma,actor.es.tree)==initial
        checker(actor);support_checker(actor);catalog_checker(actor)
        if ordered_prefix is not None and step>=ordered_prefix-1:
            ordered_spine_check(actor)
            work['ordered_spine_postconditions']+=1
            if step>=ordered_prefix:
                assert actor.work['catalog_live_group_yields']==before
                work['ordered_zero_star_suffix_deletions']+=1
    saved=endpoint.classify;replayed=set()
    def capture(row,actor,arcs,word,observer_work):
        replayed.update((e['group'],actor.owner[word[e['step']]])
            for e in row['events'])
        return saved(row,actor,arcs,word,observer_work)
    endpoint.classify=capture
    try:
        result=census(ns,aa,ww,work)
    finally:
        endpoint.classify=saved
    assert replayed==trial_pairs  # Exact identities, not equal totals only.
    assert traps['live_oracle_calls']==0
    result['checked_total_star_input']=actor.work['catalog_live_group_yields']
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=100)
    p.add_argument('--greedy',type=int,default=3)
    p.add_argument('--steps',type=int,default=40)
    p.add_argument('--n',type=int,default=16)
    p.add_argument('--seed',type=int,default=20261113)
    p.add_argument('--output',type=Path,default=HERE/'dom_union_credit_attack_results.json')
    args=p.parse_args();work=Counter();rows=[];totals=Counter();witnesses=[]
    for n in (8,10,12,16,20,24):
        ns,aa,protected,prefix=gated_family(n)
        gated=validate_word(ns,aa,prefix,work,protected,len(prefix));k=n-3
        assert gated['counts']=={'primary':k-2,'R':(k-2)**2+1}
        assert gated['checked_total_star_input']==k*k-k+1
        tail=[t for t in range(len(aa)) if t not in protected and t not in prefix]
        random.Random(args.seed+n).shuffle(tail)
        whole=validate_word(ns,aa,prefix+tail,work,protected,len(prefix))
        assert whole['counts']==gated['counts']
        assert whole['checked_total_star_input']==gated['checked_total_star_input']
        rows.append(dict(kind='gated_prefix',names=ns,arcs=aa,word=prefix,
            protected=sorted(protected),summary=gated,suffix_summary=whole,
            suffix_word=tail))
    # A non-monotone reference spine REALLY reopens suffix input. Preserve
    # these controls; the ordered-spine proof below is not a general proof.
    for seed,expected_R in ((0,60),(1,55),(2,71)):
        early=list(range(4,10));random.Random(seed).shuffle(early)
        ns,aa,protected,prefix=gated_family(12,early)
        ww,trial=greedy(ns,aa,protected,seed,40,work,prefix)
        result=validate_word(ns,aa,ww,work,protected)
        assert result['counts']['R']==expected_R
        rows.append(dict(kind='nonmonotone_spine',seed=seed,spine=early,
            names=ns,arcs=aa,word=ww,protected=sorted(protected),
            trial=trial,summary=result))
    # The small reordered shadow attack exposed real first-repair fan work,
    # but independent source proofs persist afterward. No all-parameter
    # counter formula is assumed or promoted from these exact finite rows.
    for k in (2,3,4,6,8):
        ns,aa,ww,fan=shadow(k,k)
        prefix=(0,1,2,3,4)+fan
        ns=prefix+tuple(v for v in ns if v not in set(prefix))
        result=validate_word(ns,aa,ww,work)
        rows.append(dict(kind='early_fan_shadow',k=k,summary=result))
    rng=random.Random(args.seed)
    for i in range(args.random+args.greedy):
        if i%2==0:
            early=list(range(4,args.n-2))
            if i%4==2:
                rng.shuffle(early)
            ns,aa,protected,prefix=gated_family(args.n,early)
        else:
            ns,aa,protected=protected_family(args.n,rng);prefix=[]
        assert ns[:3]==(0,1,2)
        # Initial primary edges stay first; vertex enumeration is independently
        # perturbed to stress equal-mass certificate choices.
        if not prefix:
            model=list(ns[3:]);rng.shuffle(model);ns=ns[:3]+tuple(model)
        if i<args.greedy:
            ww,trial=greedy(ns,aa,protected,args.seed+i,args.steps,work,prefix)
        else:
            tail=[t for t in range(len(aa)) if t not in protected and t not in prefix]
            rng.shuffle(tail);ww=prefix+tail;trial=None
        ordered_prefix=len(prefix) if i%4==0 else None
        result=validate_word(ns,aa,ww,work,protected,ordered_prefix)
        totals['words']+=1;totals['deletions']+=len(ww)
        totals.update(result['counts'])
        cap=result['matching']['capacity']
        totals['maximum_capacity']=max(totals['maximum_capacity'],cap)
        if i<args.greedy or cap>1:
            row=dict(kind='greedy' if i<args.greedy else 'random',id=i,
                names=ns,arcs=aa,word=ww,protected=sorted(protected),
                trial=trial,summary=result)
            rows.append(row)
            if cap>1:
                witnesses.append(row)
        if i<args.greedy:
            print(json.dumps(dict(greedy=i,deletions=len(ww),capacity=cap,
                residual=result['counts'])),flush=True)
    prior=HERE/'dom_target_union_audit_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_union_credit_attack.py',)
    result=dict(rows=rows,witnesses=witnesses,totals=dict(totals),work=dict(work),
        seed=args.seed,n=args.n,steps=args.steps,random_words=args.random,
        greedy_words=args.greedy,uniform_capacity_proved=False,
        producer_changed=False,observer_is_slow=True,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',totals=dict(totals),witnesses=len(witnesses),
        general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
