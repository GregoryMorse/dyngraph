"""Legal adversarial words for the two-wave frontier constructor.

Trial copies/lookahead belong ONLY to the adversary, are counted separately,
and never enter the online producer. Every delivered word is replayed from
scratch, with independent post-answer checks and whole-boundary oracle traps.
Finite ratios are not asymptotic bounds or lower bounds.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import copy
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import FrontierWave, NoOracle, audit_word


def checked_delete(actor, token, traps):
    with NoOracle(traps):
        actor.delete(token)
    actor.check()


def two_tier(t):
    assert t >= 4
    banks, heads = tuple(range(1,t+1)), tuple(range(t+1,2*t+1))
    names = tuple(range(2*t+1))
    arcs = [(0,b) for b in banks]+[(b,h) for h in heads for b in banks]
    traps = Counter()
    with NoOracle(traps):
        actor = FrontierWave(names, arcs)
    actor.check()
    old, word, keep = dict(actor.d), [], (t+1)//2
    for name in heads:
        head = actor.index[name]
        while sum(bool(actor.count[g]) for g in actor.head_groups[head]) > keep:
            options = [e for e in actor.certificate if actor.arcs[e][1] == head]
            token = max(options)
            checked_delete(actor, token, traps)
            word.append(token)
            assert actor.d == old
    row = actor.report()
    assert row['deletions'] == t*(t-keep)
    assert row['seed_star_group_tests'] == t*t*(t-keep)
    assert row.get('unrealized_frontier_mass',0) == 0
    assert row.get('second_calls',0) == 0
    return dict(row, t=t, word=word, live_oracle_calls=traps['live_oracle_calls'],
                scope='old-two-tier-full-H-refuter-now-linear-packets')


def grading(eras, heads):
    assert eras >= 2
    terminal = tuple(range(3*eras+1,3*eras+heads+1))
    names = tuple(range(3*eras+heads+1))
    banks = {e:(eras+2*e-1,eras+2*e) for e in range(1,eras+1)}
    arcs = [(e-1,e) for e in range(1,eras+1)]
    arcs += [(e,u) for e in banks for u in banks[e]]
    arcs += [(u,v) for v in terminal for e in banks for u in banks[e]]
    arcs += [(0,v) for v in terminal]
    token = {edge:i for i,edge in enumerate(arcs)}
    word = []
    for e in range(eras):
        for v in terminal:
            word.extend([token[0,v]] if e == 0 else [token[u,v] for u in banks[e]])
    row = audit_word(names, arcs, word)
    assert row['true_parent_changes'] == eras*heads
    assert row.get('unrealized_frontier_mass',0) == 0
    assert row.get('second_calls',0) == 0
    assert row['seed_star_group_tests'] <= (2*eras+1)*heads*(2*eras-1)
    return dict(row, eras=eras, heads=heads, word=word,
                scope='old-grading-full-family-refuter-now-local-input')


def attack_graph(size, fan, seed):
    assert size >= 8
    rng = random.Random(seed)
    edges = {(0,1),(0,2),(1,3),(3,4)}
    # B supplies short first paths. A's independent routes have a fixed
    # entry and a dense cyclic interior, where zero-level proofs may churn.
    edges.update((2,v) for v in range(1,size) if v != 2)
    edges.update((v,v+1) for v in range(4,size-1))
    edges.update((u,v) for u in range(4,size) for v in range(4,size)
                 if u != v and rng.random() < .30)
    # Exclude the fixed A-entry; every sink has many independent-in-global
    # tail groups, but may depend on one shared A-side proof in C.
    edges.update((u,v) for v in range(size,size+fan) for u in range(5,size))
    return tuple(range(size+fan)), sorted(edges)


def greedy_flat_word(size, fan, seed):
    names, arcs = attack_graph(size, fan, seed)
    traps, trials = Counter(), Counter()
    with NoOracle(traps):
        actor = FrontierWave(names, arcs)
    actor.check()
    fixed, word = dict(actor.d), []
    while True:
        best, best_token, best_key = None, None, None
        options = sorted(e for e in actor.certificate if arcs[e][1] < size)
        for token in options:
            trial = copy.deepcopy(actor)
            trials['trial_copies'] += 1
            trials['trial_copied_original_slots'] += len(arcs)
            before_mass = actor.work['unrealized_frontier_mass']
            before_packets = (actor.work['first_packet_tokens']+actor.work['second_packet_tokens'])
            with NoOracle(traps):
                trial.delete(token)
            trials['trial_native_packet_tokens'] += (
                trial.work['first_packet_tokens']+trial.work['second_packet_tokens']-before_packets)
            if trial.d != fixed:
                continue
            gain = trial.work['unrealized_frontier_mass']-before_mass
            key = (gain, trial.work['unrealized_frontier_heads']-actor.work['unrealized_frontier_heads'], -token)
            if best_key is None or key > best_key:
                best, best_token, best_key = trial, token, key
        if best is None:
            break
        actor = best
        actor.check()
        word.append(best_token)
        assert actor.d == fixed
    # The adversary's trial work is excluded only from the replayed
    # algorithm ledger, NEVER from the attack-cost report.
    replay = audit_word(names, arcs, word)
    for key in ('unrealized_frontier_mass','realized_frontier_mass',
                'first_packet_tokens','second_packet_tokens','certificate_hits'):
        assert replay.get(key,0) == actor.work[key]
    assert replay.get('true_parent_changes',0) == 0
    return dict(replay, core_size=size, fan=fan, seed=seed,
                normalized_unrealized_mass=replay.get('unrealized_frontier_mass',0)/(len(names)*len(arcs)),
                attack_cost=dict(trials), arcs=arcs, word=word,
                live_oracle_calls=traps['live_oracle_calls'],
                scope='finite-legal-flat-word-not-asymptotic-refutation')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes', default='8,12,16')
    parser.add_argument('--seeds', type=int, default=2)
    parser.add_argument('--fan-multiple', type=int, default=1)
    parser.add_argument('--output', type=Path, default=ROOT / 'dom/dom_frontier_attack_results.json')
    args = parser.parse_args()
    result = dict(
        two_tier=[two_tier(t) for t in (4,8,12,16)],
        grading=[grading(e,h) for e,h in ((4,4),(8,8),(12,12),(16,16),(5,9),(9,5))],
        flat_attacks=[greedy_flat_word(t,t*args.fan_multiple,20261063+i)
                      for t in map(int,args.sizes.split(',')) for i in range(args.seeds)],
        general_bound_closed=False,
    )
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', flat_attacks=[dict(
        core=row['core_size'],fan=row['fan'],deletions=row.get('deletions',0),
        false_mass=row.get('unrealized_frontier_mass',0),density=row['normalized_unrealized_mass'],
        trials=row['attack_cost']['trial_copies']) for row in result['flat_attacks']],
        old_refuters='all-zero-unrealized-mass',general_bound_closed=False), indent=2))


if __name__ == '__main__':
    main()
