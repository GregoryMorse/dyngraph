'''Native sparse-certificate preconditioning before retained-support search.

Solve only TREE plus surviving selected Original driver tokens (<=2n-2).
Keep every old label achieved by this subgraph and its newly rooted proof.
No truth solver, changed-head oracle, dormant star, or future word is input.
The remaining general flat incoming-group bill is still OPEN.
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
from dom_overlap_wave import overlap_wave
from dom_support_mass_packet import SupportMassPacketWave, run


class SparseSupportPacketWave(SupportMassPacketWave):
    sparse_token_copies=2

    def delete(self,token):
        complete=self.work['sparse_whole_certificate_repairs']
        stars=self.work['catalog_live_group_yields']
        packets=self.work['packet_calls']
        super().delete(token)
        if self.work['sparse_whole_certificate_repairs']>complete:
            assert self.work['catalog_live_group_yields']==stars
            assert self.work['packet_calls']==packets
        assert self.work['sparse_prepasses']==self.work['deletions']
        assert self.work['sparse_input_tokens']<=self.sparse_token_copies*(len(self.vertices)-1)*self.work['deletions']

    def _sparse_tokens(self,parent):
        tokens=set(self.es.tree_token.values())
        self.work['sparse_tree_token_reads']+=len(tokens)
        for point,e in self.driver.items():
            self.work['sparse_driver_tests']+=1
            tag=e[3]
            if tag[0]=='arc' and self.es.active[tag[1]]:
                tokens.add(tag[1])
        return tokens

    def _prepare_retention(self,parent):
        tokens=self._sparse_tokens(parent)
        assert len(tokens)<=self.sparse_token_copies*(len(parent)//2-1)
        self.work['sparse_input_tokens']+=len(tokens)
        self.work['sparse_prepasses']+=1
        result=overlap_wave(self.vertices,self.arcs,sorted(tokens),self.root,
                            primary_tree=(self.es.tree,self.es.tree_token))
        assert result.gamma.keys()==self.gamma.keys()==parent.keys()
        kept={v for v in parent if result.gamma[v]==self.gamma[v]}
        assert 0 in kept
        for v in parent:
            self.work['sparse_label_comparisons']+=1
            assert result.gamma[v]>=self.gamma[v]
            if v==0 or v not in kept:
                continue
            q=result.gparent[v]
            # Analytic sandwich makes the equal-label set predecessor-closed.
            assert q in kept
            e=result.aux_arcs[result.gedge[v]]
            assert self.gamma[q]+e[2]==self.gamma[v]
            self.gparent[v],self.driver[v]=q,e
            self.work['sparse_certified_points']+=1
        self.work['sparse_unsupported_points']+=len(parent)-len(kept)
        self.work['sparse_whole_certificate_repairs']+=int(len(kept)==len(parent))
        for key,value in result.work.items():
            self.work['sparse_'+key]+=value


def seed():
    names=(0,1,2,3,4,7,8,9,10,11)
    arcs=[(0,9),(1,2),(2,4),(3,11),(7,2),(7,4),(8,4),
          (9,3),(10,8),(11,1),(11,2),(11,7),(11,10)]
    return names,arcs,[10,1]


def pair_run(names,arcs,word,root=0,watched=()):
    new=run(names,arcs,word,root,watched,actor_class=SparseSupportPacketWave)
    old=run(names,arcs,word,root,watched,actor_class=SupportMassPacketWave)
    return dict(sparse=new,subtree=old,old_flat=old['work'].get('observer_flat_group_input',0),
                new_flat=new['work'].get('observer_flat_group_input',0),
                old_star=old['work'].get('catalog_live_group_yields',0),
                new_star=new['work'].get('catalog_live_group_yields',0))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=150)
    p.add_argument('--max-n',type=int,default=14)
    p.add_argument('--seed',type=int,default=20261084)
    p.add_argument('--sizes',default='4,8,16,32')
    p.add_argument('--exhaustive-four',action='store_true')
    p.add_argument('--output',type=Path,default=ROOT/'dom/dom_sparse_support_packet_results.json')
    args=p.parse_args()
    from dom_live_group_attack import family as comb
    from dom_firstoffer_shadow import family as shadow
    from dom_primary_splice import returning_family
    from dom_retained_packet import staircase
    rows=[]
    for k in map(int,args.sizes.split(',')):
        ns,aa,ww,fan,*_=comb(k,k)
        rows.append(dict(kind='comb',k=k,**pair_run(ns,aa,ww,watched=fan)))
        for graded in (False,True):
            ns,aa,ww,fan=shadow(k,k,graded)
            rows.append(dict(kind='shadow',k=k,graded=graded,
                             **pair_run(ns,aa,ww,watched=fan)))
        ns,aa,ww=staircase(k)
        rows.append(dict(kind='staircase',k=k,**pair_run(ns,aa,ww)))
    for k in (1,4,12):
        ns,aa,ww,_=returning_family(k)
        rows.append(dict(kind='splice',k=k,**pair_run(ns,aa,ww,root='r')))
    rows.append(dict(kind='depth_seed',**pair_run(*seed())))
    guards=[(('a',0,'b'),[('a',0),(0,'b'),('a','b'),('b',0)],[0,3,2,1],'a'),
            ((0,'a',('b',2)),[(0,'a'),('a',('b',2)),(0,('b',2)),
                              (0,('b',2)),(('b',2),('b',2))],[2,0,4,1,3],0),
            (tuple(range(129)),[(v,v+1) for v in range(128)]+[(0,128)],
             [63,128]+[v for v in range(128) if v!=63],0)]
    for ns,aa,ww,root in guards:
        rows.append(dict(kind='guard',**pair_run(ns,aa,ww,root)))
    work,old_work,rng,deletions=Counter(),Counter(),random.Random(args.seed),0
    for _ in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        ns=tuple(range(n))
        aa=[(u,v) for u in ns for v in ns if rng.random()<.27]
        aa=[e for e in aa for _ in range(rng.randrange(1,4))]
        ww=list(range(len(aa)))
        rng.shuffle(ww)
        row=pair_run(ns,aa,ww)
        work.update(row['sparse']['work'])
        old_work.update(row['subtree']['work'])
        deletions+=len(ww)
    result=dict(rows=rows,seed=args.seed,words=args.random,deletions=deletions,
                work=dict(work),subtree_work=dict(old_work),
                sparse_preconditioner_proved=True,general_bound_closed=False,
                producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                base_sha256=hashlib.sha256((ROOT/'dom/dom_retained_offer.py').read_bytes()).hexdigest(),
                subtree_sha256=hashlib.sha256((ROOT/'dom/dom_support_mass_packet.py').read_bytes()).hexdigest())
    if args.exhaustive_four:
        choices=[(u,v) for u in range(4) for v in range(4) if u!=v]
        count=0
        for mask in range(1<<len(choices)):
            aa=[e for i,e in enumerate(choices) if mask>>i&1]
            for t in range(len(aa)):
                run(tuple(range(4)),aa,[t],actor_class=SparseSupportPacketWave)
                count+=1
        assert count==24576
        result['exhaustive_four_transitions']=count
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',words=args.random,deletions=deletions,
                         star=work['catalog_live_group_yields'],
                         old_star=old_work['catalog_live_group_yields'],
                         flat=work['observer_flat_group_input'],
                         old_flat=old_work['observer_flat_group_input'],
                         whole_repairs=work['sparse_whole_certificate_repairs'],
                         output=str(args.output),general_bound_closed=False)))


if __name__=='__main__':
    main()
