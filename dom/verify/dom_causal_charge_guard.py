"""SLOW causal-charge guards; no producer, feed or headline theorem.

The fixed-primary-tree seed refutes a FOREST claim, but its one-cycle
component admits unit endpoint capacity. Attack that surviving global
hypothesis with legal internal returns. Every answer is fixed before the
independent checker and charge analysis. No matching state feeds an update.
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
from dom_causal_incidence_audit import audit
from dom_causal_orientation import causal_components,minimum_capacity,summarize


def charge_account(row):
    """Unconditional counting lemma, not a bound on the cycle returns."""
    histories = {}
    for e in row['events']:
        histories.setdefault(e['group'],set()).add((e['causal_tail'],e['causal_head']))
    distinct = joins = returns = 0
    for pairs in histories.values():
        components = causal_components(list(pairs))
        distinct += len(pairs)
        joins += sum(c['vertices']-1 for c in components)
        returns += sum(c['independent_cycles'] for c in components)
    assert distinct == joins+returns
    assert joins <= row['groups']*max(row['n']-1,0)
    assert row['U'] <= 4*distinct
    assert row['U'] <= 4*(row['groups']*max(row['n']-1,0)+returns)
    return dict(distinct=distinct,forest_joins=joins,cycle_returns=returns,U=row['U'])


def cycle_seed():
    names = tuple(range(13))
    arcs = [(0,1),(0,2),(2,7),(12,9),(1,4),(5,11),(8,11),
            (9,11),(6,3),(11,12),(12,5),(3,10),(4,8),(1,6),
            (11,4),(7,6),(4,3),(6,5),(6,10),(3,6),(8,10),
            (9,12),(6,12),(10,6),(8,3),(1,9),(9,10),(7,8),(8,12)]
    deleted = [(7,6),(8,10),(8,11),(8,3),(12,9),(3,10)]
    return names,arcs,[arcs.index(e) for e in deleted]


def seed_guard(work):
    names,arcs,word = cycle_seed()
    row,*_,actor = audit(names,arcs,word,details=True,fixed_tree=True)
    group = actor.owner[arcs.index((3,6))]
    events = [e for e in row['events'] if e['group'] == group]
    assert [e['step'] for e in events] == [1,3,5]
    assert all(e['selected_tail']==10 for e in events)
    pairs = [(e['causal_tail'],e['causal_head']) for e in events]
    assert pairs == [(8,10),(8,3),(3,10)]
    components = causal_components(pairs)
    assert components == [dict(vertices=3,edges=3,independent_cycles=1)]
    assert minimum_capacity(pairs,work)[0] == 1
    assert row['U'] == 26
    return dict(names=names,arcs=arcs,word=word,tested_arc=(3,6),
                events=events,components=components,summary=summarize(row,work),
                charge_account=charge_account(row),
                primary_tree_fixed=True,forest_claim_refuted=True,
                pseudoforest_claim_proved=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutations',type=int,default=600)
    parser.add_argument('--seed',type=int,default=20261097)
    parser.add_argument('--output',type=Path,default=HERE/'dom_causal_charge_guard_results.json')
    args = parser.parse_args()
    work,rng = Counter(),random.Random(args.seed)
    fixture = seed_guard(work)
    names,base,original_word = cycle_seed()
    back = [(10,3),(3,8),(10,8)]
    maximum,cycles,deletions = 1,1,0
    refuters,accounts = [],Counter()
    for i in range(args.mutations):
        mask = 1+i%7
        arcs = base+[e for j,e in enumerate(back) if mask&(1<<j)]
        extra = list(range(len(base),len(arcs)))
        word = original_word[1:]+extra
        rng.shuffle(word)
        word = original_word[:1]+word
        # No fixed-tree assumption on mutations. The ordinary observer
        # charges label/ES rises and permanent losses before counting U.
        row,*_ = audit(names,arcs,word,details=True)
        summary = summarize(row,work)
        accounts.update(charge_account(row))
        maximum = max(maximum,summary['maximum_distinct_capacity'])
        cycles = max(cycles,summary['max_component_cycles'])
        deletions += len(word)
        if summary['maximum_distinct_capacity']>1:
            refuters.append(dict(mutation=i,arcs=arcs,word=word,summary=summary))
    files = ('dom_causal_charge_guard.py','dom_causal_orientation.py',
             'dom_causal_incidence_audit.py','dom_head_target_packet.py',
             'dom_stable_certificate_packet.py','dom_sparse_support_packet.py',
             'dom_support_mass_packet.py','dom_live_group_packet.py',
             'dom_retained_packet.py','dom_retained_offer.py','dom_overlap_wave.py')
    result = dict(seed=args.seed,mutations=args.mutations,deletions=deletions,
                  fixture=fixture,maximum_distinct_capacity=maximum,
                  maximum_component_cycles=cycles,refuters=refuters,work=dict(work),
                  aggregate_charge_account=dict(accounts),
                  observer_is_slow=True,producer_changed=False,
                  pseudoforest_claim_refuted=bool(refuters),
                  endpoint_orientation_bound_proved=False,general_bound_closed=False,
                  source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in files})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',mutations=args.mutations,deletions=deletions,
                          maximum_distinct_capacity=maximum,
                          maximum_component_cycles=cycles,
                          pseudoforest_claim_refuted=bool(refuters),
                          general_bound_closed=False,output=str(args.output))))


if __name__ == '__main__':
    main()
