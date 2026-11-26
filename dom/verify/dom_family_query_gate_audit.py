'''Independent all-prefix query-gate/native-equivalence and cut tests.

No checker selects an update. Frozen TargetUnion is preserved. Identical
winning tuples preserve its ENTIRE descriptor/certificate/input sequence.
The exact split bill O((m+n+mn+P)log(n+1)+Q) still has OPEN packet
residual P and ordinary-search residual Q. No blanket log removal.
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
from dom_family_query_gate import CutMarkerForest,FamilyGatePacketWave
from dom_target_union_audit import ObservedUnion
import dom_residual_endpoint_charge as endpoint
from dom_global_credit_policy import quiet_family
from dom_causal_bicycle import composed_family
from dom_primary_rotor_attack import family as rotor,nested_family
from dom_primary_rotor_attack import initial_ancestor
from dom_immediate_target_audit import frontier_family
from dom_live_group_attack import family as comb
from dom_firstoffer_shadow import family as shadow
from dom_closure_decision import reverse_chain
from dom_primary_splice import returning_family
from dom_union_credit_attack import gated_family
from dom_union_credit_attack import native_R
from dom_frontier_wave import NoOracle
from dom_retained_packet import checker,support_checker
from dom_live_group_packet import catalog_checker


class ObservedGate(endpoint.ObservedSemantic,FamilyGatePacketWave):
    '''Post-answer phase accounting only; never influences an operation.'''
    def delete(self,t):
        self.phase_era_start=self.packet_era;self.phase_reads=[]
        super().delete(t)

    def _incoming(self,h):
        for t in super()._incoming(h):
            self.phase_reads.append((h,self.owner[t],self.packet_era>self.phase_era_start))
            yield t


def late_chain(k,T,H,dense=False):
    assert k>=4 and T>=1 and H>=1
    fan=tuple(range(3,3+H));chain=tuple(range(3+H,3+H+k))
    y=3+H+k;tails=tuple(range(y+1,y+1+T));w=y+1+T;ns=tuple(range(w+1))
    aa=[(0,1),(0,2),(2,y)]+[(1,v) for v in fan+chain]+[(1,y)]
    aa += [(y,v) for v in tails]
    aa += [(tails[0],b) for b in fan]
    aa += [(y,v) for v in chain]
    aa += [(u,b) for u in tails[1:] for b in fan]
    aa += list(zip(chain[1:],chain))+[(chain[0],y)]
    if dense:
        aa += [(u,b) for i,u in enumerate(chain) for b in chain[i+1:]]
    aa += [(2,w),(w,chain[-1])]
    assert len(ns)==k+H+T+5
    assert len(aa)==3*k+T+(T+1)*H+6+(k*(k-1)//2 if dense else 0)
    return ns,aa,[aa.index((2,y))]


def path(parent,u,v):
    left=[];x=u
    while x is not None:
        left.append(x);x=parent[x]
    right=[];x=v
    while x not in left:
        assert x is not None;right.append(x);x=parent[x]
    return left[:left.index(x)+1]+right[::-1]


def forest_checks(rng,work):
    rows=[]
    for shape,n in (('path',128),('star',128),('broom',128),('random',128)):
        parent={0:None}
        for v in range(1,n):
            parent[v]=v-1 if shape=='path' else 0 if shape=='star' else (
                v-1 if v<n//2 else n//2-1) if shape=='broom' else rng.randrange(v)
        forest=CutMarkerForest(parent,work);word=list(parent);rng.shuffle(word)
        for v in word:
            forest.mark(v)
            for _ in range(100):
                u,b=rng.randrange(n),rng.randrange(n)
                q=forest.query(u,b);pp=path(parent,u,b)
                assert (q is not None)==any(x in forest.marked for x in pp)
                assert q is None or q in pp and q in forest.marked
                work['independent_cut_queries']+=1
        forest.close_account()
        rows.append(dict(shape=shape,n=n,relabel_mass=forest.relabel_mass,
            walk_tasks=forest.walk_steps))
    return rows


def compare(ns,aa,ww,work,root=0):
    traps=Counter()
    with NoOracle(traps):
        old=ObservedUnion(ns,aa,root)
        new=ObservedGate(ns,aa,root)
    signature=lambda a:(a.d,a.gamma,a.gparent,a.driver,a.certificate,
        a.es.distance,a.es.parent_token,a.star_reads)
    assert signature(old)==signature(new)
    P=Q=P_init=Q_init=0;initial_D=dict(old.d)
    for t in ww:
        cause_primary=old.es.parent_token.get(old.arcs[t][1])==t
        successes=new.work['gate_success_queries']
        queries=new.work['grounded_path_queries']
        old_R=native_R(old,t,traps,work)
        new_R=native_R(new,t,traps,work)
        assert old_R==new_R
        assert [(h,g) for h,g,pkt in new.phase_reads]==new.observed_reads
        for h,g,pkt in new.phase_reads:
            if g in new_R:
                if pkt:
                    P+=1
                else:
                    Q+=1
                u,b=new.arcs[new.members[g][0]]
                initial_chain=cause_primary and initial_ancestor(initial_D,new.arcs[t][1],u)
                if initial_chain:
                    if pkt:
                        P_init+=1
                    else:
                        Q_init+=1
        assert signature(old)==signature(new)
        assert old.work['catalog_live_group_yields']==new.work['catalog_live_group_yields']
        assert new.work['gate_success_queries']-successes<=len(ns)
        assert new.work['grounded_path_queries']-queries==new.work['gate_success_queries']-successes
        for a in (old,new):
            checker(a);support_checker(a);catalog_checker(a)
        # Independently recompute EVERY current cache slot, after answer.
        from dom_cached_failure import TreeIndex
        index=TreeIndex(new.d,new.root)
        for g,ts in enumerate(new.members):
            u,b=new.arcs[ts[0]]
            expected=None
            if new.group_count[g]>0 and u in new.d and b in new.d and b!=new.root:
                h=new.d[b];expected=(h,index.child(h,u,Counter()))
            assert new.anchors.cache[g]==expected,(t,g,new.anchors.cache[g],expected)
            work['independent_anchor_slots']+=1
        work['identical_checked_prefixes']+=1
    assert traps['live_oracle_calls']==0
    assert new.work['gate_success_queries']+new.work['gate_failed_queries']==old.work['grounded_path_queries']
    assert new.work['gate_refresh_incident_groups']<=2*len(new.members)*(len(ns)+1)
    assert new.work['gate_forest_vertices']<=3*len(ns)*len(ww)
    return dict(n=len(ns),m=len(aa),deletions=len(ww),
        star_input=new.work['catalog_live_group_yields'],
        old_forward_queries=old.work['grounded_path_queries'],
        successful_queries=new.work['gate_success_queries'],
        failed_queries=new.work['gate_failed_queries'],
        cut_walk_tasks=new.work['gate_walk_tasks'],
        weighted_relabels=new.work['gate_weight_relabels'],
        anchor_initial=new.work['gate_anchor_initial_groups'],
        anchor_incidence_refresh=new.work['gate_refresh_incident_groups'],
        funded_endpoints=new.work['gate_funded_endpoint_changes'],
        packet_residual_P=P,search_residual_Q=Q,
        packet_other_P=P-P_init,search_other_Q=Q-Q_init,
        packet_input_tokens=new.work['packet_input_tokens'],
        live_oracle_calls=0,entire_policy_identical=True,
        general_bound_closed=False)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=100)
    p.add_argument('--seed',type=int,default=20261115)
    p.add_argument('--output',type=Path,default=HERE/'dom_family_query_gate_results.json')
    args=p.parse_args();rng=random.Random(args.seed);work=Counter();rows=[]
    cuts=forest_checks(rng,work)
    for k in (4,8,16,32):
        for dense in (False,True):
            ns,aa,ww=late_chain(k,8,8,dense)
            with NoOracle(Counter()):
                seed=ObservedUnion(ns,aa)
            assert len(aa)-1 not in seed.certificate
            row=compare(ns,aa,ww,work)
            expected=(k-2)*(k-3)//2 if dense else k-3
            assert row['packet_other_P']==expected
            assert row['packet_residual_P']==64+k-3+expected
            assert row['funded_endpoints']==0
            rows.append(dict(kind='late_chain',k=k,dense=dense,
                names=ns,arcs=aa,word=ww,summary=row))
    for k,T,H in ((4,1,1),(8,1,7),(8,7,1),(12,3,11),(12,11,3)):
        ns,aa,ww=late_chain(k,T,H,True)
        row=compare(ns,aa,ww,work)
        assert row['packet_other_P']==(k-2)*(k-3)//2
        assert row['packet_residual_P']==T*H+k-3+(k-2)*(k-3)//2
        rows.append(dict(kind='late_chain_asymmetric',k=k,T=T,H=H,
            names=ns,arcs=aa,word=ww,summary=row))
    for name,f,a,b in (('rotor',rotor,8,8),('nested',nested_family,4,4),
            ('bicycle',composed_family,8,3),('comb',comb,16,16),
            ('shadow',shadow,16,16),('reverse',reverse_chain,16,16),
            ('frontier',frontier_family,16,8)):
        data=f(a,a,b) if name=='rotor' else f(a,a,a,b) if name=='nested' else f(a,b)
        ns,aa,ww=data[:3]
        rows.append(dict(kind=name,summary=compare(ns,aa,ww,work)))
    for H in (0,1,32,64):
        rows.append(dict(kind='quiet',H=H,summary=compare(*quiet_family(H),work)))
    _,aa,ww=quiet_family(0);ns=(0,1,2,3,8,4,5,6,7)
    aa=aa+[(3,8),(2,8),(4,8),(8,2)]
    rows.append(dict(kind='decoy',summary=compare(ns,aa,ww,work)))
    for k in (1,4,8):
        ns,aa,ww,*_=returning_family(k)
        rows.append(dict(kind='returning',k=k,summary=compare(ns,aa,ww,work,root='r')))
    for n in (8,16,24):
        ns,aa,protected,prefix=gated_family(n)
        suffix=[t for t in range(len(aa)) if t not in protected and t not in prefix]
        rng.shuffle(suffix)
        rows.append(dict(kind='gated',n=n,summary=compare(ns,aa,prefix+suffix,work)))
    for ns,aa,ww,root in (
        (tuple(range(6)),[(3,0),(3,1),(0,2),(1,2),(2,4),(4,0),(4,4),(4,5)],
            [2,5,6,0,3,1,4,7],3),
        ((None,0,'a',('b',1)),[(None,0),(0,'a'),('a',0),('a',('b',1)),
            (('b',1),('b',1)),(None,('b',1))],[2,4,0,3,1,5],None)):
        rows.append(dict(kind='root_guard',summary=compare(ns,aa,ww,work,root)))
    totals=Counter()
    for i in range(args.random):
        n=rng.randrange(2,17);ns=tuple(range(n))
        aa=[e for e in ((u,v) for u in ns for v in ns if rng.random()<.3)
            for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)));rng.shuffle(ww)
        row=compare(ns,aa,ww,work)
        for k,v in row.items():
            if isinstance(v,int) and not isinstance(v,bool):
                totals[k]+=v
    prior=HERE/'dom_primary_rotor_attack_results.json';frozen=json.loads(prior.read_text())
    for f,h in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,h),f
    deps=tuple(frozen['source_sha256'])+('dom_family_query_gate.py','dom_family_query_gate_audit.py')
    result=dict(rows=rows,cut_tests=cuts,random_words=args.random,seed=args.seed,
        totals=dict(totals),work=dict(work),tight_query_gate_proved=True,
        anchor_refresh_bill_proved=True,residual_bound_proved=False,
        general_bound_closed=False,proofs_mechanically_certified=False,
        baseline_sources_changed=False,
        prototype_backend_adapter_single_threaded=True,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=len(rows),totals=dict(totals),
        work=dict(work),general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
