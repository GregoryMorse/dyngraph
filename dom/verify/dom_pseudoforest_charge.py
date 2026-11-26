'''SLOW post-answer first-cycle account; not a producer or a change feed.

One first cycle per component is paid by vertex coupons. Only dependent
incidences beyond a pseudoforest are spilled. U <= 4Gn + 4B is a proved
counting lemma; B=O(Gn) on every legal native word remains UNPROVED.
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
from dom_causal_charge_guard import cycle_seed
from dom_causal_incidence_audit import audit
from dom_causal_orientation import causal_components,orient


def basis(pairs,work):
    '''Maximum-size pseudoforest subset; at most one cycle per component.'''
    assert len(pairs)==len(set(pairs)), 'phases are not distinct deletions'
    parent,size,cyclic={},{},{}
    accepted,spilled=[],[]

    def find(v):
        if v not in parent:
            parent[v]=v;size[v]=1;cyclic[v]=False
        while parent[v]!=v:
            work['basis_find_steps']+=1
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v

    for i,(u,v) in enumerate(pairs):
        work['basis_edge_tests']+=1
        a,b=find(u),find(v)
        if a==b:
            if cyclic[a]:
                spilled.append(i)
                continue
            cyclic[a]=True
        else:
            if cyclic[a] and cyclic[b]:
                spilled.append(i)
                continue
            if size[a]<size[b]:a,b=b,a
            parent[b]=a
            size[a]+=size[b]
            cyclic[a]=cyclic[a] or cyclic[b]
        accepted.append(i)
    components=causal_components(pairs)
    excess=sum(max(0,c['edges']-c['vertices']) for c in components)
    forest_components=sum(c['independent_cycles']==0 for c in components)
    assert len(spilled)==excess
    assert len(accepted)==len(parent)-forest_components
    kept=[pairs[i] for i in accepted]
    assert all(c['independent_cycles']<=1 for c in causal_components(kept))
    assignment,cut=orient(kept,1,work)
    assert cut is None and len(assignment)==len(kept)
    return dict(accepted=accepted,spilled=spilled,
                vertex_assignment={i:assignment[j] for j,i in enumerate(accepted)},
                vertices=len(parent),forest_components=forest_components,
                excess=excess,components=components)


def charge(row,work):
    histories=defaultdict(list)
    for event in row['events']:
        histories[event['group']].append((event['causal_tail'],event['causal_head']))
    assert sum(map(len,histories.values()))==row['U']
    total=Counter({key:0 for key in ('paid_phase_reads','spilled_phase_reads','B',
                                    'distinct','accepted','used_vertices','forest_components')})
    coupons=set()
    offenders=[]
    for group,phases in histories.items():
        counts=Counter(phases)
        assert max(counts.values(),default=0)<=4
        pairs=list(counts)
        result=basis(pairs,work)
        for i in result['accepted']:
            vertex=result['vertex_assignment'][i]
            for phase in range(counts[pairs[i]]):
                coupon=group,vertex,phase
                assert coupon not in coupons
                coupons.add(coupon)
                total['paid_phase_reads']+=1
        spilled_reads=sum(counts[pairs[i]] for i in result['spilled'])
        total['spilled_phase_reads']+=spilled_reads
        total['B']+=result['excess']
        total['distinct']+=len(pairs)
        total['accepted']+=len(result['accepted'])
        total['used_vertices']+=result['vertices']
        total['forest_components']+=result['forest_components']
        if result['excess']:
            first=result['spilled'][0]
            assignment,cut=orient(pairs[:first+1],1,work)
            assert assignment is None and cut['internal']>cut['capacity_mass']
            offenders.append(dict(group=group,pairs=pairs,
                                  spilled=result['spilled'],components=result['components'],
                                  first_excess_index=first,first_excess_cut=cut))
    assert total['paid_phase_reads']+total['spilled_phase_reads']==row['U']
    assert total['distinct']==total['accepted']+total['B']
    assert total['accepted']==total['used_vertices']-total['forest_components']
    assert total['paid_phase_reads']<=4*row['groups']*row['n']
    assert total['spilled_phase_reads']<=4*total['B']
    assert row['U']<=4*(row['groups']*row['n']+total['B'])
    return dict(U=row['U'],**dict(total),offenders=offenders)


def counting_guards(rng,work):
    fixtures=[([(0,1),(1,2)],0),
              ([(0,1),(1,2),(2,0)],0),
              ([(0,1),(1,0)],0),
              ([(0,0),(1,1),(0,1)],1),
              ([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(2,3)],1),
              ([(0,1),(1,2),(2,0),(0,3),(3,4),(4,0)],1),
              ([(None,0),(0,None),(None,(1,2)),((1,2),0)],1)]
    for pairs,expected in fixtures:
        for _ in range(8):
            shuffled=pairs[:];rng.shuffle(shuffled)
            result=basis(shuffled,work)
            assert result['excess']==expected
            if expected:
                first=result['spilled'][0]
                assignment,cut=orient(shuffled[:first+1],1,work)
                assert assignment is None and cut['internal']>cut['capacity_mass']
    for _ in range(200):
        n=rng.randrange(1,9)
        pairs=[(u,v) for u in range(n) for v in range(n) if rng.random()<.3]
        basis(pairs,work)
    return dict(fixtures=len(fixtures),shuffles=8,random_histories=200,
                synthetic_only=True,not_legal_dominator_counterexamples=True)


def unchanged_failure_row_guard(work):
    from dom_cycle_composition import family
    names,arcs,deleted=family(1,3)
    row,*_,actor=audit(names,arcs,[arcs.index(e) for e in deleted],
                      details=True,fixed_tree=True)
    watcher=13
    group=actor.owner[arcs.index((watcher,6))]
    phases=[(e['causal_tail'],e['causal_head']) for e in row['events']
            if e['group']==group]
    pairs=list(dict.fromkeys(phases))
    assert pairs==[(8,10),(8,3),(3,10)]
    # In EVERY G-6 the watcher is a leaf reached only by 0->1->watcher.
    # Thus both its failure-tree ancestor and descendant rows are constant.
    assert [(u,v) for u,v in arcs if v==watcher]==[(1,watcher)]
    assert [(u,v) for u,v in arcs if u==watcher]==[(watcher,6)]
    assert [(u,v) for u,v in arcs if v==1]==[(0,1)]
    assert (0,1) not in deleted and (1,watcher) not in deleted
    b=basis(pairs,work)
    assert b['excess']==0 and len(b['accepted'])==3
    return dict(names=names,arcs=arcs,deleted_edges=deleted,tested_arc=(watcher,6),
                causal_pairs=pairs,vertex_coupons=list(b['vertex_assignment'].values()),
                failure_ancestors=[0,1,watcher],failure_descendants=[watcher],
                failure_row_unchanged=True,cycle_rank=1,excess=0,
                own_failure_fact_charge_refuted=True,account=charge(row,work))


def frozen_coverage():
    manifests=('dom_causal_orientation_results.json','dom_causal_orientation_stress.json',
               'dom_causal_orientation_random_stress.json','dom_causal_charge_guard_results.json',
               'dom_causal_charge_guard_stress.json','dom_cycle_composition_results.json',
               'dom_cycle_composition_stress.json','dom_causal_structured_results.json')
    checked=[]
    for name in manifests:
        path=HERE/name
        data=json.loads(path.read_text(encoding='utf-8'))
        for f,digest in data['source_sha256'].items():
            assert source_matches_receipt(HERE/f,digest),(name,f)
        maximum=data.get('maximum_distinct_capacity',
                         data.get('maximum_random_distinct_capacity'))
        assert maximum is not None
        checked.append(dict(manifest=name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                            maximum_distinct_capacity=maximum,
                            B_zero_on_full_record_summaries=maximum<=1,
                            finite_summary_check_not_universal_proof=True))
        # Composition's maximum covers random words, not its stock rows.
        if 'maximum_random_distinct_capacity' in data:
            for row in data['rows']:
                assert row['summary']['maximum_distinct_capacity']<=1
    return checked


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=200)
    parser.add_argument('--max-n',type=int,default=20)
    parser.add_argument('--seed',type=int,default=20261103)
    parser.add_argument('--output',type=Path,default=HERE/'dom_pseudoforest_charge_results.json')
    args=parser.parse_args()
    rng,work,totals=random.Random(args.seed),Counter(),Counter()
    guards=counting_guards(rng,work)
    first_cycle=unchanged_failure_row_guard(work)
    frozen=frozen_coverage()
    rows=[]
    names,arcs,word=cycle_seed()
    row,*_=audit(names,arcs,word,details=True,fixed_tree=True)
    rows.append(dict(kind='cycle_seed',account=charge(row,work)))
    from dom_closure_decision import reverse_chain
    for k in (2,4,8,16):
        names,arcs,word,*_=reverse_chain(k,2)
        row,*_=audit(names,arcs,word,details=True,flat=True,fixed_tree=True)
        rows.append(dict(kind='reverse_chain',k=k,account=charge(row,work)))
    counters=[]
    for i in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        names=tuple(range(n))
        arcs=[e for e in ((u,v) for u in names for v in names if rng.random()<.3)
              for _ in range(rng.randrange(1,4))]
        word=list(range(len(arcs)));rng.shuffle(word)
        row,*_=audit(names,arcs,word,details=True)
        account=charge(row,work)
        totals.update({k:v for k,v in account.items() if isinstance(v,int)})
        totals['deletions']+=len(word)
        if account['B']:
            counters.append(dict(word_index=i,names=names,arcs=arcs,word=word,account=account))
    sources=('dom_pseudoforest_charge.py','dom_causal_charge_guard.py',
             'dom_causal_incidence_audit.py','dom_causal_orientation.py',
             'dom_cycle_composition.py','dom_head_target_packet.py',
             'dom_retained_offer.py','dom_overlap_wave.py')
    result=dict(seed=args.seed,words=args.random,totals=dict(totals),work=dict(work),
                counting_guards=guards,first_cycle_without_failure_facts=first_cycle,
                frozen_coverage=frozen,rows=rows,counterexamples=counters,
                counting_bound_proved=True,geometry_bound_proved=False,
                observer_is_slow=True,observer_linear_space_claim=False,
                producer_changed=False,general_bound_closed=False,
                source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in sources})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,totals=dict(totals),
                         geometry_counterexamples=len(counters),general_bound_closed=False,
                         output=str(args.output))))


if __name__=='__main__':
    main()
