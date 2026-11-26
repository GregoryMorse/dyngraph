'''SLOW post-answer incidence audit, NOT a new dominator producer.

Observe actual incoming-group yields of HeadTargetPacketWave. Classify
the residual U only AFTER the native answer. Histograms may use O(Gn)
or more research memory and are NEVER read by the producer.

The constant (tested group, genuine deleted TAIL) cap is FALSE on the
legal SourceShadow word: (T_0 -> hub, last source) is read k-1 times.
The same-group/deleted-HEAD and total-per-group bounds remain unproved.
Finite multiplicities do not close either general running-time theorem.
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
from dom_head_target_packet import HeadTargetPacketWave
from dom_live_group_packet import catalog_checker
from dom_retained_packet import checker,support_checker


class ObservedHeadTarget(HeadTargetPacketWave):
    '''Counters/logging only. All producer choices delegate unchanged.'''
    def delete(self,token):
        self.observed_reads=[]
        super().delete(token)

    def _incoming(self,head):
        for t in super()._incoming(head):
            self.observed_reads.append((head,self.owner[t]))
            yield t


def audit(names,arcs,word,root=0,flat=False,details=False,fixed_tree=False):
    traps,observer=Counter(),Counter()
    with NoOracle(traps):
        a=ObservedHeadTarget(names,arcs,root)
    tail,head,selected,group=Counter(),Counter(),Counter(),Counter()
    events=[]
    initial_gamma,initial_answer,initial_tree=dict(a.gamma),dict(a.d),a.es.tree
    degree=Counter(a.arcs[members[0]][1] for members in a.members)
    terminal=set()
    for step,t in enumerate(word):
        old_gamma,old_driver=dict(a.gamma),dict(a.driver)
        old_distance=dict(a.es.distance)
        before=sum(a.star_reads.values())
        last=a.group_count[a.owner[t]]==1
        causal_tail,causal_head=a.arcs[t]
        with NoOracle(traps):
            a.delete(t)
        # Fix the answer BEFORE independent checks or classifications.
        checker(a)
        support_checker(a)
        catalog_checker(a)
        assert len(a.observed_reads)==sum(a.star_reads.values())-before
        observer['all_observed_star_reads']+=len(a.observed_reads)
        if flat:
            assert a.gamma==initial_gamma and a.d==initial_answer
        if fixed_tree:
            assert a.es.tree==initial_tree
        kinds={}
        for h in {h for h,g in a.observed_reads}:
            observer['classification_head_visits']+=1
            p=2*h
            assert p in a.gamma and p in old_gamma
            old_tail=old_driver[p][0]//2
            lost=2*old_tail+1 not in a.gamma
            v=old_tail
            while v is not None and v!=h:
                observer['classification_dominator_parent_steps']+=1
                v=a.d.get(v)
            loop=not lost and v==h
            kind=('gamma' if a.gamma[p]>old_gamma[p] else
                  'own' if last and h==causal_head else
                  'tail' if lost else 'loop' if loop else
                  'es' if a.es.distance[h]>old_distance[h] else 'U')
            kinds[h]=(kind,old_tail)
            if kind in ('tail','loop'):
                old_group=a.owner[old_driver[p][3][1]]
                assert old_group not in terminal
                terminal.add(old_group)
        for h,g in a.observed_reads:
            kind,old_tail=kinds[h]
            observer[kind+'_reads']+=1
            if kind!='U':
                continue
            tail[g,causal_tail]+=1
            head[g,causal_head]+=1
            selected[g,old_tail]+=1
            group[g]+=1
            if details:
                events.append(dict(step=step,group=g,head=a.names[h],
                    causal_tail=a.names[causal_tail],causal_head=a.names[causal_head],
                    selected_tail=a.names[old_tail]))
    squares=sum(d*d for d in degree.values())
    assert observer['gamma_reads']<=4*len(a.members)*len(names)
    assert observer['own_reads']<=4*squares
    assert observer['tail_reads']+observer['loop_reads']<=4*squares
    assert observer['es_reads']<=4*len(a.members)*len(names)
    paid=sum(observer[k+'_reads'] for k in ('gamma','own','tail','loop','es'))
    assert paid+observer['U_reads']==observer['all_observed_star_reads']
    assert sum(tail.values())==sum(head.values())==sum(group.values())==observer['U_reads']
    assert traps['live_oracle_calls']==0

    def top(counter,two=True):
        out=[]
        for key,count in counter.most_common(4):
            g,x=key if two else (key,None)
            u,v=a.arcs[a.members[g][0]]
            out.append(dict(group=g,arc=(a.names[u],a.names[v]),
                            vertex=a.names[x] if x is not None else None,count=count))
        return out

    row=dict(n=len(names),m=len(arcs),groups=len(a.members),deletions=len(word),
        U=observer['U_reads'],paid=paid,observer_work=dict(observer),
        max_tail=max(tail.values(),default=0),max_head=max(head.values(),default=0),
        max_selected=max(selected.values(),default=0),max_group=max(group.values(),default=0),
        tail_keys=len(tail),head_keys=len(head),group_keys=len(group),
        top_tail=top(tail),top_head=top(head),top_group=top(group,False),
        events=events,live_oracle_calls=0,post_answer_only=True,
        observer_is_slow=True,observer_linear_space_claim=False,
        general_bound_closed=False)
    return row,tail,head,a


def shadow_law(k,graded=False):
    from dom_firstoffer_shadow import family,layout
    names,arcs,word,fan=family(k,k,graded)
    row,tail,head,a=audit(names,arcs,word,flat=True,details=k<=4,fixed_tree=True)
    _,riders,sources,targets,ladder,keys,fan=layout(k,k,graded)
    t=arcs.index((targets[0],4))
    g,u=a.owner[t],a.index[sources[-1]]
    assert tail[g,u]==k-1
    last_steps=[s for s,token in enumerate(word) if arcs[token][0]==sources[-1]]
    assert len(last_steps)==k-1
    if k<=4:
        exact=[e['step'] for e in row['events'] if
               e['group']==g and e['causal_tail']==sources[-1]]
        assert exact==last_steps
    return dict(kind='shadow',k=k,graded=graded,
                fixed_group=(targets[0],4),fixed_deleted_tail=sources[-1],
                exact_fixed_tail_multiplicity=k-1,
                causal_tail_constant_cap_refuted=True,**row)


def reordered_shadow(k,column=False,early_fan=False):
    from dom_firstoffer_shadow import family,layout
    names,arcs,word,fan=family(k,k)
    _,riders,sources,targets,ladder,keys,fan=layout(k,k)
    token={e:t for t,e in enumerate(arcs)}
    if column:
        word=[token[3,4]]
        for source in sources:
            order=targets[1:]+targets[:1]
            word.extend(token[source,v] for v in order
                        if (source,v)!=(sources[-1],targets[0]))
    if early_fan:
        names=(0,1,2,3,4)+fan+riders+sources+targets+ladder
        assert len(set(names))==len(names)
    row,*_=audit(names,arcs,word,flat=True,fixed_tree=True)
    return dict(kind='shadow_reordered',k=k,column=column,early_fan=early_fan,**row)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=200)
    p.add_argument('--max-n',type=int,default=16)
    p.add_argument('--seed',type=int,default=20261090)
    p.add_argument('--sizes',default='2,4,8,12,16')
    p.add_argument('--parallel',action='store_true')
    p.add_argument('--output',type=Path,default=ROOT/'dom/dom_causal_incidence_audit_results.json')
    args=p.parse_args()
    from dom_live_group_attack import family as comb
    from dom_primary_splice import returning_family
    from dom_sparse_support_packet import seed
    rows=[]
    for k in map(int,args.sizes.split(',')):
        if k>=2:
            rows.extend(shadow_law(k,graded) for graded in (False,True))
            rows.extend(reordered_shadow(k,column,early)
                        for column in (False,True) for early in (False,True))
        if k>=3:
            ns,aa,ww,*_=comb(k,k)
            row,*_=audit(ns,aa,ww,flat=True,fixed_tree=True)
            rows.append(dict(kind='comb',k=k,**row))
    for k in (1,4,12):
        ns,aa,ww,*_=returning_family(k)
        row,*_=audit(ns,aa,ww,'r',flat=True)
        rows.append(dict(kind='splice',k=k,**row))
    row,*_=audit(*seed())
    rows.append(dict(kind='depth_seed',**row))
    rng=random.Random(args.seed)
    totals,maximum=Counter(),Counter()
    witnesses=[]
    deletions=0
    for i in range(args.random):
        n=rng.randrange(3,args.max_n+1)
        ns=tuple(range(n))
        aa=[(u,v) for u in ns for v in ns if rng.random()<.3]
        if args.parallel:
            aa=[e for e in aa for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)))
        rng.shuffle(ww)
        root=rng.randrange(n) if i%5==4 else 0
        row,*_=audit(ns,aa,ww,root)
        totals.update(row['observer_work'])
        deletions+=len(ww)
        for key in ('max_tail','max_head','max_selected','max_group'):
            if row[key]>maximum[key]:
                maximum[key]=row[key]
                witnesses.append(dict(word_id=i,key=key,value=row[key],names=ns,
                                      arcs=aa,word=ww,root=root,summary=row))
    source_files=('dom_causal_incidence_audit.py','dom_head_target_packet.py',
                  'dom_retained_offer.py','dom_stable_certificate_packet.py',
                  'dom_sparse_support_packet.py')
    result=dict(rows=rows,seed=args.seed,words=args.random,deletions=deletions,
                parallel=args.parallel,random_work=dict(totals),random_maximum=dict(maximum),
                record_witnesses=witnesses,post_answer_only=True,observer_is_slow=True,
                causal_tail_constant_cap_refuted=True,causal_head_cap_proved=False,
                total_per_group_cap_proved=False,general_bound_closed=False,
                source_sha256={name:hashlib.sha256((ROOT/'dom'/name).read_bytes()).hexdigest()
                               for name in source_files})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,deletions=deletions,
        U=totals['U_reads'],maximum=dict(maximum),output=str(args.output),
        causal_tail_constant_cap_refuted=True,general_bound_closed=False)))


if __name__=='__main__':
    main()
