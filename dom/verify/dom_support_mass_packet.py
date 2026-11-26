'''Native subtree-priority retained support repair: an OPEN general bill.

Only the eager interior order changes. Count current valid selected
descendants once, then try larger retained subtrees first. No Gamma,
dominator solve, SCC, snapshot, or boundary oracle supplies the order.
This is a scheduling candidate, not a closed component-entry theorem.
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
from dom_live_group_packet import LiveGroupPacketWave, run as catalog_run


def run(*args, **kwargs):
    result = catalog_run(*args, **kwargs)
    result.pop('eager_flat_live_group_bound_refuted')
    result['parent_policy_eager_bound_refuted'] = True
    result['subtree_priority_bound_open'] = True
    return result


class SupportMassPacketWave(LiveGroupPacketWave):
    def _interior_order(self, parent, children, roots):
        order, todo = [], [0]+list(roots)
        for v in todo:
            order.append(v)
            self.work['support_mass_point_tests'] += 1
            for c in children[v]:
                self.work['support_mass_child_tests'] += 1
                todo.append(c)
        assert len(order) == len(parent) and len(set(order)) == len(parent)
        sizes = {v:1 for v in parent}
        for v in reversed(order):
            for c in children[v]:
                sizes[v] += sizes[c]
                self.work['support_mass_accumulations'] += 1
        result = sorted(parent,key=lambda v:(-sizes[v],v))
        self.work['support_mass_order_vertices'] += len(result)
        return result


def comb_audit(k, heads):
    from dom_live_group_attack import family
    n,a,w,f,_,_,_,old_z = family(k,heads)
    row=run(n,a,w,watched=f,actor_class=SupportMassPacketWave)
    assert row['work']['observer_rising_group_input']==0
    assert row['work'].get('watched_head_star_input_tests',0)==0
    assert row['work'].get('packet_calls',0)==0
    expected=(3*k*k+k-10)//2 if k%2==0 else (3*k*k+2*k-5)//2
    assert row['work']['catalog_live_group_yields']==expected
    return dict(k=k,heads=heads,eager_fan_input=old_z,
                subtree_group_input=expected,**row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=150)
    parser.add_argument('--max-n',type=int,default=14)
    parser.add_argument('--seed',type=int,default=20261080)
    parser.add_argument('--sizes',default='4,6,8,12,16,24,32')
    parser.add_argument('--output',type=Path,default=ROOT/'dom/dom_support_mass_packet_results.json')
    args=parser.parse_args()
    from dom_firstoffer_shadow import family as shadow
    from dom_primary_splice import returning_family
    from dom_retained_packet import staircase
    combs=[comb_audit(k,k) for k in map(int,args.sizes.split(','))]
    asymmetric_combs=[comb_audit(k,h) for k,h in ((3,1),(5,7),(7,3),(10,13),(13,5))]
    families=[]
    for graded in (False,True):
        for t in (2,4,8,12,16,24):
            n,a,w,f=shadow(t,t,graded)
            families.append(dict(kind='shadow',t=t,graded=graded,
                                 **run(n,a,w,watched=f,actor_class=SupportMassPacketWave)))
    for k in (2,4,8,12,16,24,32):
        n,a,w=staircase(k)
        families.append(dict(kind='staircase',k=k,
                             **run(n,a,w,actor_class=SupportMassPacketWave)))
    for k in (1,2,4,8,16):
        n,a,w,_=returning_family(k)
        families.append(dict(kind='splice',k=k,
                             **run(n,a,w,root='r',actor_class=SupportMassPacketWave)))
    work, deletions, rng = Counter(),0,random.Random(args.seed)
    for _ in range(args.random):
        n=rng.randrange(2,args.max_n+1)
        names=tuple(range(n))
        arcs=[(u,v) for u in names for v in names if rng.random()<.27]
        arcs=[e for e in arcs for _ in range(rng.randrange(1,4))]
        word=list(range(len(arcs)))
        rng.shuffle(word)
        row=run(names,arcs,word,actor_class=SupportMassPacketWave)
        work.update(row['work'])
        deletions+=len(word)
    result=dict(combs=combs,asymmetric_combs=asymmetric_combs,
                families=families,seed=args.seed,
                random_words=args.random,random_deletions=deletions,work=dict(work),
                producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                base_sha256=hashlib.sha256((ROOT/'dom/dom_retained_offer.py').read_bytes()).hexdigest(),
                catalog_sha256=hashlib.sha256((ROOT/'dom/dom_live_group_packet.py').read_bytes()).hexdigest(),
                subtree_priority_bound_open=True,general_bound_closed=False)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',random_deletions=deletions,
                         comb_fan_input=sum(r['work'].get('watched_head_star_input_tests',0) for r in combs),
                         output=str(args.output),general_bound_closed=False)))


if __name__=='__main__':
    main()
