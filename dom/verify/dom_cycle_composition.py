"""SLOW shared-bank cycle-composition adversary; no change feed or theorem.

Compose the legal fixed-TREE triangle at one tested head and one bank.
First-offer ordering, private-vertex ordering and watcher width are varied.
Every native answer precedes independent correctness and global-charge checks.
Finite rows do not prove pseudoforests or R=O(Gn).
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_causal_charge_guard import cycle_seed,charge_account
from dom_causal_incidence_audit import ObservedHeadTarget,audit
from dom_causal_orientation import summarize
from dom_frontier_wave import NoOracle


def family(copies,watchers=0,hidden=False):
    assert copies>=1 and watchers>=0
    names,base,_ = cycle_seed()
    names = list(names)
    shared = {0,1,2,6,7,8}
    private = [v for v in names if v not in shared]
    arcs,maps = [],[]
    for i in range(copies):
        mapping = {v:v for v in shared}
        for v in private:
            if i==0:
                mapping[v]=v
            else:
                mapping[v]=len(names)
                names.append(len(names))
        maps.append(mapping)
        order = base[:]
        if hidden and i>0:
            # Keep the live primary 6->10 first, but try to cache a
            # head-dependent 9->10 instead of the independent bank entry.
            order.remove((9,10))
            order.insert(order.index((8,10)),(9,10))
        for u,v in order:
            edge = mapping[u],mapping[v]
            if edge not in arcs:
                arcs.append(edge)
    extra = []
    for _ in range(watchers):
        v = len(names)
        names.append(v)
        extra.extend([(1,v),(v,6)])
    # Watchers have only the A route: no independent Gamma-zero offer.
    # Place their candidate records before every usable head-6 fallback.
    where = arcs.index((7,6))
    arcs[where:where] = extra
    deleted = [(7,6)]
    for i,mapping in enumerate(maps):
        deleted.extend((mapping[u],mapping[v]) for u,v in
                       ((8,10),(8,11),(8,3),(12,9),(3,10)))
        if i+1<copies:
            deleted.extend([(mapping[3],6),(mapping[10],6)])
    assert len(names)==7*copies+6+watchers
    assert len(arcs)==23*copies+6+2*watchers
    assert len(deleted)==7*copies-1
    return names,arcs,deleted


def permute_input(names,arcs,rng,work):
    # Fix the actual initial primary tree, then permute only its unused
    # incidence order. This is adversarial graph construction, never an
    # input supplied to a live update or a checker-derived answer.
    with NoOracle(Counter()):
        initial = ObservedHeadTarget(names,arcs,0)
    tree = [arcs[t] for t in sorted(initial.es.tree_token.values())]
    tree_set = set(tree)
    rest = [e for e in arcs if e not in tree_set]
    rng.shuffle(rest)
    named = list(names)
    rng.shuffle(named)
    work['adversary_initial_constructions'] += 1
    work['adversary_input_arc_visits'] += len(arcs)
    work['adversary_tree_protection_nodes'] += len(tree)
    return named,tree+rest


def run(names,arcs,deleted,work):
    row,*_ = audit(names,arcs,[arcs.index(e) for e in deleted],
                  details=True,fixed_tree=True)
    work['checked_deletions'] += len(deleted)
    return dict(n=len(names),m=len(arcs),deletions=len(deleted),
                account=charge_account(row),summary=summarize(row,work))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=800)
    p.add_argument('--seed',type=int,default=20261099)
    p.add_argument('--output',type=Path,default=HERE/'dom_cycle_composition_results.json')
    args = p.parse_args()
    work,rng,rows = Counter(),random.Random(args.seed),[]
    counterexamples,max_capacity,max_cycles = [],0,0
    for copies in (1,2,3,4,8):
        for width in (0,7,19):
            for hidden in (False,True):
                ns,es,ds = family(copies,width,hidden)
                answer = run(ns,es,ds,work)
                rows.append(dict(copies=copies,width=width,hidden=hidden,**answer))
                if answer['summary']['maximum_distinct_capacity']>1:
                    counterexamples.append(dict(kind='stock',names=ns,arcs=es,
                                                deleted_edges=ds,**answer))
    totals = Counter()
    for i in range(args.random):
        copies,width = rng.choice((2,3,4)),rng.choice((0,1,7))
        ns,es,ds = family(copies,width,bool(rng.randrange(2)))
        ns,es = permute_input(ns,es,rng,work)
        answer = run(ns,es,ds,work)
        totals.update(answer['account'])
        summary = answer['summary']
        max_capacity = max(max_capacity,summary['maximum_distinct_capacity'])
        max_cycles = max(max_cycles,summary['max_component_cycles'])
        if summary['maximum_distinct_capacity']>1:
            counterexamples.append(dict(word_id=i,names=ns,arcs=es,
                                        deleted_edges=ds,**answer))
    files = ('dom_cycle_composition.py','dom_causal_charge_guard.py',
             'dom_causal_orientation.py','dom_causal_incidence_audit.py',
             'dom_head_target_packet.py','dom_stable_certificate_packet.py',
             'dom_sparse_support_packet.py','dom_support_mass_packet.py',
             'dom_live_group_packet.py','dom_retained_packet.py',
             'dom_retained_offer.py','dom_overlap_wave.py')
    result = dict(seed=args.seed,random_words=args.random,rows=rows,
                  counterexamples=counterexamples,aggregate_random_account=dict(totals),
                  maximum_random_distinct_capacity=max_capacity,
                  maximum_random_component_cycles=max_cycles,work=dict(work),
                  observer_is_slow=True,producer_changed=False,
                  endpoint_one_refuted=bool(counterexamples),
                  cycle_return_bound_proved=False,general_bound_closed=False,
                  source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in files})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',random_words=args.random,
                          checked_deletions=work['checked_deletions'],
                          maximum_random_distinct_capacity=max_capacity,
                          maximum_random_component_cycles=max_cycles,
                          endpoint_one_refuted=bool(counterexamples),
                          general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
