'''POST-ANSWER audit of candidate retained-support depth currencies.

The native producer never reads these classifications or the truth checker.
This observer prices neither flat depth drops nor arbitrary support resets.
It tests a tempting pointwise implication, not the general theorem.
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
from dom_frontier_wave import NoOracle
from dom_live_group_packet import catalog_checker
from dom_retained_packet import checker, support_checker
from dom_support_mass_packet import SupportMassPacketWave


def support_depth(actor):
    children={v:[] for v in actor.gamma}
    for v,q in actor.gparent.items():
        children[q].append(v)
    depth,todo={0:0},[0]
    for q in todo:
        for v in children[q]:
            assert v not in depth
            depth[v]=depth[q]+1
            todo.append(v)
    assert depth.keys()==actor.gamma.keys()
    return depth


def audit(names,arcs,word,root=0):
    traps,work,events,failures=Counter(),Counter(),[],[]
    terminal_groups=set()
    with NoOracle(traps):
        actor=SupportMassPacketWave(names,arcs,root)
    degree=Counter(actor.arcs[t][1] for t in (members[0] for members in actor.members))
    for step,t in enumerate(word):
        old_gamma,old_depth=dict(actor.gamma),support_depth(actor)
        old_driver,old_parent=dict(actor.driver),actor.es.tree
        old_gparent=dict(actor.gparent)
        old_distance=dict(actor.es.distance)
        old_reads=dict(actor.star_reads)
        group_last=actor.group_count[actor.owner[t]]==1
        with NoOracle(traps):
            actor.delete(t)
        # Every classification and independent check is AFTER the answer.
        checker(actor)
        support_checker(actor)
        catalog_checker(actor)
        depth=support_depth(actor)
        for head in actor.vertices:
            point=2*head
            if point not in depth or point not in old_depth:
                continue
            diff=depth[point]-old_depth[point]
            if diff>0:
                work['weighted_support_depth_rises']+=degree[head]*diff
            elif diff<0:
                work['weighted_support_depth_drops']+=degree[head]*(-diff)
                if actor.gamma[point]==old_gamma[point]:
                    work['weighted_flat_support_depth_drops']+=degree[head]*(-diff)
            reads=actor.star_reads[head]-old_reads[head]
            if not reads:
                continue
            tag=old_driver[point][3]
            own_death=group_last and actor.arcs[t][1]==head
            tail_lost=old_driver[point][0] not in actor.gamma
            tail=old_driver[point][0]//2
            v=tail
            while v is not None and v!=head:
                v=actor.d.get(v)
            semantic_loop=not tail_lost and v==head
            raised=actor.gamma[point]>old_gamma[point]
            es_raised=actor.es.distance[head]>old_distance[head]
            tree_changed=actor.es.tree!=old_parent
            kind=('gamma' if raised else 'own' if own_death else
                  'tail' if tail_lost else 'loop' if semantic_loop else
                  'es' if es_raised else 'depth' if diff>0 else 'unfunded')
            work[kind+'_reads']+=reads
            if kind in ('tail','loop'):
                g=actor.owner[tag[1]]
                assert g not in terminal_groups
                terminal_groups.add(g)
            event=dict(step=step,token=t,head=actor.names[head],reads=reads,
                       kind=kind,support_before=old_depth[point],support_after=depth[point],
                       gamma_before=old_gamma[point],gamma_after=actor.gamma[point],
                       es_before=old_distance[head],es_after=actor.es.distance[head],
                       tree_changed=tree_changed,old_driver=old_driver[point],
                       new_driver=actor.driver[point],
                       selected_tail_lost=tail_lost,selected_semantic_loop=semantic_loop,
                       point_parent_before=old_gparent[point],
                       point_parent_after=actor.gparent[point])
            events.append(event)
            if kind=='unfunded':
                failures.append(dict(names=names,arcs=arcs,root=root,
                                     prefix=word[:step+1],event=event))
    assert work['gamma_reads']<=4*len(actor.members)*len(names)
    # A group may first become a semantic return and later physically die.
    # These are TWO separately one-shot accounts, not one shared credit.
    squared_degree=sum(d*d for d in degree.values())
    assert work['own_reads']<=4*squared_degree
    assert work['tail_reads']+work['loop_reads']<=4*squared_degree
    assert work['es_reads']<=4*len(actor.members)*len(names)
    work['proved_paid_input']=sum(work[k+'_reads'] for k in ('gamma','own','tail','loop','es'))
    work['remaining_compatibility_input']=work['depth_reads']+work['unfunded_reads']
    assert sum(actor.star_reads.values())==work['proved_paid_input']+work['remaining_compatibility_input']
    assert traps['live_oracle_calls']==0
    return dict(work=dict(work),events=events,failures=failures,
                post_answer_only=True,general_bound_closed=False)


def depth_seed():
    names=(0,1,2,3,4,7,8,9,10,11)
    arcs=[(0,9),(1,2),(2,4),(3,11),(7,2),(7,4),(8,4),
          (9,3),(10,8),(11,1),(11,2),(11,7),(11,10)]
    row=audit(names,arcs,[10,1])
    e=row['failures'][-1]['event']
    assert (e['step'],e['head'],e['reads'])==(1,4,3)
    assert (e['gamma_before'],e['gamma_after'])==(3,3)
    assert (e['es_before'],e['es_after'])==(5,5)
    assert (e['support_before'],e['support_after'])==(9,9)
    assert (e['old_driver'][3][1],e['new_driver'][3][1])==(2,6)
    assert not e['selected_tail_lost'] and not e['selected_semantic_loop']
    return dict(names=names,arcs=arcs,word=[10,1],**row)


def shrink(failure):
    '''SLOW research minimizer. Accept only a last-deletion residual.'''
    names=list(failure['names'])
    arcs=[tuple(e) for e in failure['arcs']]
    word=list(failure['prefix'])
    root=failure['root']
    work=Counter()

    def accept(ns,aa,ww):
        work['native_replays']+=1
        work['replayed_deletions']+=len(ww)
        row=audit(tuple(ns),aa,ww,root)
        finals=[f for f in row['failures'] if f['event']['step']==len(ww)-1]
        return finals[0] if finals else None

    current=accept(names,arcs,word)
    assert current is not None
    changing=True
    while changing:
        changing=False
        for i in range(len(word)-1):
            candidate=word[:i]+word[i+1:]
            found=accept(names,arcs,candidate)
            if found is not None:
                word,current=candidate,found
                changing=True
                break
        if changing:
            continue
        for i in range(len(arcs)):
            if i==word[-1]:
                continue
            aa=arcs[:i]+arcs[i+1:]
            ww=[t-(t>i) for t in word if t!=i]
            found=accept(names,aa,ww)
            if found is not None:
                arcs,word,current=aa,ww,found
                changing=True
                break
        if changing:
            continue
        for v in names:
            if v==root or v in arcs[word[-1]]:
                continue
            keep=[i for i,e in enumerate(arcs) if v not in e]
            index={t:i for i,t in enumerate(keep)}
            aa=[arcs[t] for t in keep]
            ww=[index[t] for t in word if t in index]
            ns=[x for x in names if x!=v]
            found=accept(ns,aa,ww)
            if found is not None:
                names,arcs,word,current=ns,aa,ww,found
                changing=True
                break
    return dict(failure=current,minimizer_work=dict(work),
                minimal_under_tested_single_removals=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=200)
    parser.add_argument('--max-n',type=int,default=14)
    parser.add_argument('--seed',type=int,default=20261082)
    parser.add_argument('--shrink-first',action='store_true')
    parser.add_argument('--output',type=Path,default=ROOT/'dom/dom_support_depth_audit_results.json')
    args=parser.parse_args()
    rng,work,first,words,deletions=random.Random(args.seed),Counter(),None,0,0
    for i in range(args.random):
        n=rng.randrange(3,args.max_n+1)
        names=tuple(range(n))
        arcs=[(u,v) for u in names for v in names if rng.random()<.3]
        word=list(range(len(arcs)))
        rng.shuffle(word)
        row=audit(names,arcs,word)
        work.update(row['work'])
        if row['failures'] and first is None:
            first=dict(word_id=i,**row['failures'][0])
        words+=1
        deletions+=len(word)
    result=dict(seed=args.seed,words=words,deletions=deletions,work=dict(work),
                permanent_depth_seed=depth_seed(),
                first_unfunded=first,depth_only_implication_refuted=first is not None,
                shrunk_first=shrink(first) if args.shrink_first and first else None,
                producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                actor_sha256=hashlib.sha256((ROOT/'dom/dom_support_mass_packet.py').read_bytes()).hexdigest(),
                post_answer_only=True,general_bound_closed=False)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=words,deletions=deletions,
                         work=dict(work),depth_only_implication_refuted=first is not None,
                         output=str(args.output),general_bound_closed=False)))


if __name__=='__main__':
    main()
