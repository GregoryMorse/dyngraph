'''SLOW all-live-arc adversary with a proved permanent head certificate.

Broader than permutations of a fixed death list: every unprotected initial
arc may genuinely disappear, including preparatory non-certificate arcs.
Protected paths are known ONLY to the adversary. Native choices and answers
never read them. No finite run proves the global excess bound.
'''
from __future__ import annotations

import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
from dom_causal_quiet_reset import family,protected_path_proof,run
from dom_causal_incidence_audit import ObservedHeadTarget
from dom_causal_orientation import causal_components,trial_residual
from dom_frontier_wave import NoOracle


def excess(pairs):
    return sum(max(0,c['edges']-c['vertices']) for c in causal_components(pairs))


def arena():
    names,arcs,original_word=family()
    proof=protected_path_proof(names,arcs,original_word)
    paths=(proof['red'],proof['blue'])
    protected={arcs.index(e) for p in paths for e in zip(p,p[1:])}
    word=[t for t in range(len(arcs)) if t not in protected]
    # The proof is uniform over this larger deletion alphabet, not merely
    # the original prescribed word. Neither path edge can be deleted.
    protected_path_proof(names,arcs,word)
    assert (13,6) in {arcs[t] for t in protected}
    return names,arcs,original_word[:7],protected,proof


def greedy(names,arcs,prefix,protected,seed,work):
    '''Offline clone trials can choose legal input, never an update answer.'''
    rng=random.Random(seed)
    traps=Counter()
    with NoOracle(traps):
        actor=ObservedHeadTarget(names,arcs,0)
    group=actor.owner[arcs.index((13,6))]
    causes=set()
    word=[]

    def execute(state,t):
        old_gamma=dict(state.gamma)
        old_driver=dict(state.driver)
        old_distance=dict(state.es.distance)
        with NoOracle(traps):
            state.delete(t)
        assert state.gamma[2*state.index[6]]==0
        assert state.es.distance[state.index[6]]==3
        return {(u,v) for g,u,v in trial_residual(
            state,old_gamma,old_driver,old_distance,t,work) if g==group}

    for t in prefix:
        causes.update(execute(actor,t));word.append(t)
    while True:
        candidates=[t for t in range(len(arcs))
                    if actor.es.active[t] and t not in protected]
        if not candidates:
            break
        best=None
        for t in candidates:
            trial=copy.deepcopy(actor)
            work['cloned_native_states']+=1
            new=causes|execute(trial,t)
            # Prefer actual excess, then additional distinct incidence.
            # Final random tie-break admits preparatory non-C deletions;
            # candidates are deliberately ALL live unprotected arcs.
            score=(excess(new),len(new),rng.random())
            if best is None or score>best[0]:
                best=(score,t,trial,new)
        _,t,actor,causes=best
        word.append(t)
    assert traps['live_oracle_calls']==0
    return word,dict(distinct=len(causes),focused_excess=excess(causes),
                     causes=sorted(causes),trials_include_non_certificate=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=200)
    parser.add_argument('--greedy',type=int,default=3)
    parser.add_argument('--seed',type=int,default=20261107)
    parser.add_argument('--output',type=Path,default=HERE/'dom_causal_protected_adversary_results.json')
    args=parser.parse_args()
    names,arcs,prefix,protected,proof=arena()
    rng=random.Random(args.seed)
    work,totals=Counter(),Counter()
    witnesses=[]
    greedy_rows=[]
    for i in range(args.greedy):
        word,trial_summary=greedy(names,arcs,prefix,protected,args.seed+i,work)
        row,_=run(names,arcs,word,work)
        assert len(row['focused_distinct'])==trial_summary['distinct']
        assert excess(row['focused_distinct'])==trial_summary['focused_excess']
        greedy_rows.append(dict(word=word,trial_summary=trial_summary,summary=row))
    for i in range(args.random):
        trial_arcs=arcs[:]
        if i%2:
            # Legal INITIAL incidence order changes, never a supplied tree.
            rng.shuffle(trial_arcs)
        prefix_edges=[arcs[t] for t in prefix]
        protected_edges={arcs[t] for t in protected}
        tail=[t for t,e in enumerate(trial_arcs)
              if e not in protected_edges and e not in prefix_edges]
        rng.shuffle(tail)
        word=[trial_arcs.index(e) for e in prefix_edges]+tail
        row,_=run(names,trial_arcs,word,work)
        focused_B=excess(row['focused_distinct'])
        totals['words']+=1
        totals['deletions']+=len(word)
        totals['U']+=row['account']['U']
        totals['B']+=row['account']['B']
        totals['maximum_B']=max(totals['maximum_B'],row['account']['B'])
        totals['focused_B']+=focused_B
        totals['maximum_focused_B']=max(totals['maximum_focused_B'],focused_B)
        violations=row['travel_audit']['gamma_plus_level_violations']
        totals['head_travel_violations']+=len(violations)
        if focused_B or violations:
            witnesses.append(dict(word_id=i,names=names,arcs=trial_arcs,word=word,
                                  focused_B=focused_B,summary=row))
    prior=HERE/'dom_causal_quiet_reset_results.json'
    frozen=json.loads(prior.read_text(encoding='utf-8'))
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    dependencies=tuple(frozen['source_sha256'])+('dom_causal_protected_adversary.py',)
    result=dict(seed=args.seed,random_words=args.random,totals=dict(totals),
                greedy_rows=greedy_rows,witnesses=witnesses,work=dict(work),
                protected_path_proof=proof,initial_arena=dict(names=names,arcs=arcs,
                protected_tokens=sorted(protected)),
                producer_changed=False,observer_is_slow=True,
                observer_linear_space_claim=False,general_bound_closed=False,
                frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
                source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest()
                               for f in dependencies})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',totals=dict(totals),greedy=args.greedy,
                         witnesses=len(witnesses),general_bound_closed=False,
                         output=str(args.output))))


if __name__=='__main__':
    main()
