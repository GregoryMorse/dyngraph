'''Native previous-certificate preconditioning; the global U bill is OPEN.

Do NOT drop still-live previous TREE tokens when UnitES changes parents.
K = current TREE + current selected drivers + surviving previous certificate,
with <=3(n_r-1) tokens. The equal-label/predecessor-closure proof still applies.
Every physical deletion missing the previous certificate has zero star/packet
input. This proves a guard, not a lifetime bound for certificate losses.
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
from dom_sparse_support_packet import SparseSupportPacketWave, seed
from dom_support_mass_packet import run


class StableCertificatePacketWave(SparseSupportPacketWave):
    sparse_token_copies=3

    def _sparse_tokens(self,parent):
        tokens=super()._sparse_tokens(parent)
        for t in self.certificate:
            self.work['stable_old_certificate_token_tests']+=1
            u,v=self.arcs[t]
            if self.es.active[t] and 2*u+1 in parent and 2*v+1 in parent:
                tokens.add(t)
        return tokens

    def delete(self,token):
        miss=token not in self.certificate
        before=dict(self.gamma) if miss else None
        self.work['stable_guard_point_copies']+=len(before) if miss else 0
        complete=self.work['sparse_whole_certificate_repairs']
        super().delete(token)
        if miss:
            self.work['stable_original_certificate_misses']+=1
            assert self.gamma==before
            assert self.work['sparse_whole_certificate_repairs']==complete+1
            self.work['stable_miss_fast_returns']+=1


class CausalSeedSupportPacketWave(StableCertificatePacketWave):
    '''One paid incoming-star seed at the genuine deleted arc's head.'''
    sparse_token_copies=4

    def __init__(self,names,arcs,root=0):
        super().__init__(names,arcs,root)
        degree=Counter()
        for members in self.members:
            degree[self.arcs[members[0]][1]]+=1
            self.work['causal_initial_group_tests']+=1
        self.causal_seed_budget=sum(d*d for d in degree.values())
        self.causal_head=None

    def delete(self,token):
        last=self.group_count[self.owner[token]]==1
        head=self.arcs[token][1]
        self.causal_head=head if last and head!=self.root else None
        try:
            super().delete(token)
        finally:
            self.causal_head=None
        assert self.work['causal_seed_group_tests']<=self.causal_seed_budget

    def _sparse_tokens(self,parent):
        tokens=super()._sparse_tokens(parent)
        head=self.causal_head
        if head is not None and 2*head+1 in parent:
            g=self.group_first[head]
            while g is not None:
                self.work['causal_seed_group_tests']+=1
                assert self.group_count[g]>0
                u,v=self.arcs[self.members[g][0]]
                assert v==head
                if u!=v and 2*u+1 in parent:
                    tokens.add(self._representative(g))
                g=self.group_next[g]
        return tokens


def compare(names,arcs,word,root=0,watched=(),actor_class=StableCertificatePacketWave):
    old=run(names,arcs,word,root,watched,actor_class=SparseSupportPacketWave)
    new=run(names,arcs,word,root,watched,actor_class=actor_class)
    return dict(n=len(names),m=len(arcs),deletions=len(word),old=old,new=new,
                old_star=old['work'].get('catalog_live_group_yields',0),
                new_star=new['work'].get('catalog_live_group_yields',0),
                old_flat=old['work'].get('observer_flat_group_input',0),
                new_flat=new['work'].get('observer_flat_group_input',0))


def main(default_actor_class=None,default_output=None,producer_file=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=150)
    p.add_argument('--max-n',type=int,default=14)
    p.add_argument('--seed',type=int,default=20261086)
    p.add_argument('--sizes',default='4,8,16,32')
    p.add_argument('--exhaustive-four',action='store_true')
    p.add_argument('--causal-seed',action='store_true')
    p.add_argument('--output',type=Path,default=default_output or ROOT/'dom/dom_stable_certificate_packet_results.json')
    args=p.parse_args()
    actor_class=default_actor_class or (CausalSeedSupportPacketWave if args.causal_seed else StableCertificatePacketWave)
    causal_seed=issubclass(actor_class,CausalSeedSupportPacketWave)
    def test(*a,**kw):
        return compare(*a,**kw,actor_class=actor_class)
    from dom_live_group_attack import family as comb
    from dom_firstoffer_shadow import family as shadow
    from dom_primary_splice import returning_family
    from dom_retained_packet import staircase
    rows=[]
    for k in map(int,args.sizes.split(',')):
        ns,aa,ww,fan,*_=comb(k,k)
        rows.append(dict(kind='comb',k=k,**test(ns,aa,ww,watched=fan)))
        for graded in (False,True):
            ns,aa,ww,fan=shadow(k,k,graded)
            rows.append(dict(kind='shadow',k=k,graded=graded,
                             **test(ns,aa,ww,watched=fan)))
        ns,aa,ww=staircase(k)
        rows.append(dict(kind='staircase',k=k,**test(ns,aa,ww)))
    for k in (1,4,12):
        ns,aa,ww,_=returning_family(k)
        rows.append(dict(kind='splice',k=k,**test(ns,aa,ww,root='r')))
    rows.append(dict(kind='depth_seed',**test(*seed())))
    ns=(0,2,3,4,6,7,9,10,12)
    aa=[(0,4),(0,9),(2,6),(3,6),(4,3),(6,7),(7,12),
        (9,2),(9,10),(10,2),(12,2)]
    row=test(ns,aa,[7])
    assert (row['old_star'],row['new_star'],row['old_flat'],row['new_flat'])==(1,0,1,0)
    rows.append(dict(kind='live_previous_tree_seed',names=ns,arcs=aa,word=[7],**row))
    guards=[(('a',0,'b'),[('a',0),(0,'b'),('a','b'),('b',0)],[0,3,2,1],'a'),
            ((0,'a',('b',2)),[(0,'a'),('a',('b',2)),(0,('b',2)),
                              (0,('b',2)),(('b',2),('b',2))],[2,0,4,1,3],0),
            (tuple(range(129)),[(v,v+1) for v in range(128)]+[(0,128)],
             [63,128]+[v for v in range(128) if v!=63],0)]
    for ns,aa,ww,root in guards:
        rows.append(dict(kind='guard',**test(ns,aa,ww,root)))
    newwork,oldwork,rng,deletions=Counter(),Counter(),random.Random(args.seed),0
    for _ in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        ns=tuple(range(n))
        aa=[(u,v) for u in ns for v in ns if rng.random()<.27]
        aa=[e for e in aa for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)))
        rng.shuffle(ww)
        row=test(ns,aa,ww)
        oldwork.update(row['old']['work'])
        newwork.update(row['new']['work'])
        deletions+=len(ww)
    result=dict(rows=rows,seed=args.seed,words=args.random,deletions=deletions,
                work=dict(newwork),old_work=dict(oldwork),
                certificate_miss_guard_proved=True,causal_seed=causal_seed,
                causal_seed_budget_proved=causal_seed,general_bound_closed=False,
                producer_sha256=hashlib.sha256((producer_file or Path(__file__)).read_bytes()).hexdigest(),
                sparse_sha256=hashlib.sha256((ROOT/'dom/dom_sparse_support_packet.py').read_bytes()).hexdigest(),
                base_sha256=hashlib.sha256((ROOT/'dom/dom_retained_offer.py').read_bytes()).hexdigest())
    if default_actor_class is not None:
        result['head_target_stop_proved']=True
        result['head_discovery_bound_closed']=False
        result['runner_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if args.exhaustive_four:
        choices=[(u,v) for u in range(4) for v in range(4) if u!=v]
        count=0
        for mask in range(1<<len(choices)):
            aa=[e for i,e in enumerate(choices) if mask>>i&1]
            for t in range(len(aa)):
                run(tuple(range(4)),aa,[t],actor_class=actor_class)
                count+=1
        assert count==24576
        result['exhaustive_four_transitions']=count
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,deletions=deletions,
                         old_star=oldwork['catalog_live_group_yields'],
                         new_star=newwork['catalog_live_group_yields'],
                         old_flat=oldwork['observer_flat_group_input'],
                         new_flat=newwork['observer_flat_group_input'],
                         misses=newwork['stable_original_certificate_misses'],
                         output=str(args.output),general_bound_closed=False)))


if __name__=='__main__':
    main()
