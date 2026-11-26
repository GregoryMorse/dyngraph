"""Legal fixed-ES, flat-D adversary against the native shared side cache.

The protected second tree is used ONLY to select a legal deletion word.
The live actor cannot read it. Native initial/compressed certificates,
residual searches, and cache writes remain unchanged and fully counted.
This is constructor research, not a weighted opaque-cut refutation.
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
sys.path.append(str(ROOT / "lnf"))
from dom_search_forest import BulkRepair


def layered(layers, width, seed=None):
    assert layers >= 2 and width >= 3
    banks = [tuple(range(3+i*width, 3+(i+1)*width)) for i in range(layers)]
    vertices = tuple(range(3+layers*width))
    arcs = [(0, 1), (0, 2)] + [(1, v) for v in banks[0]]
    order = [2, 0] + list(range(3, width)) + [1]
    arcs += [(2, banks[0][j]) for j in order]
    forward = [0, 2] + list(range(3, width)) + [1]
    for previous, current in zip(banks, banks[1:]):
        arcs += [(previous[j], v) for j in forward for v in current]
    for bank in banks:
        arcs += [(u, v) for u in bank for v in bank if u != v]
    for i, bank in enumerate(banks):
        for earlier in banks[:i]:
            arcs += [(u, v) for u in bank for v in earlier]
    assert len(arcs) == len(set(arcs))
    assert len(arcs) == 2+2*width+(layers-1)*width**2+layers*width*(width-1) \
                         +layers*(layers-1)*width**2//2
    if seed is not None:
        random.Random(seed).shuffle(arcs)
    return vertices, arcs, banks


def attack(layers, width, max_steps=None, seed=None):
    vertices, arcs, banks = layered(layers, width, seed)
    actor = BulkRepair(vertices, arcs, 0)
    actor.check()
    flat, levels, parents = dict(actor.d), dict(actor.es.level), dict(actor.es.parent)
    assert all(p == actor.root for v, p in flat.items() if v != actor.root)
    for i, bank in enumerate(banks):
        for external in bank:
            v = actor.index[external]
            eligible = (1, 2) if i == 0 else banks[i-1]
            assert actor.arcs[parents[v]][0] in {actor.index[x] for x in eligible}
            assert levels[v] == i+2
    token_of = {arc: i for i, arc in enumerate(arcs)}
    primary = {token for token in parents.values() if token is not None}
    first_tree = {token_of[0, 1], token_of[0, 2]}
    for i, bank in enumerate(banks):
        source = 1 if i == 0 else banks[i-1][0]
        first_tree.update(token_of[source, v] for v in bank)
    candidates = []
    for rail in range(1, width):
        secondary = {token_of[0, 1], token_of[0, 2]}
        for i, bank in enumerate(banks):
            source = 2 if i == 0 else banks[i-1][rail]
            secondary.update(token_of[source, v] for v in bank)
        protected = primary | first_tree | secondary
        candidates.append((len(protected & actor.certificate), rail, protected))
    _, rail, protected = min(candidates, key=lambda row: row[:2])
    # This is a test-only existence certificate. For every layer vertex,
    # q/left-spine and z/rail paths have disjoint interiors; the live
    # implementation is not given any of its missing arcs.
    initial_certificate = sorted(actor.certificate)
    initial_outside = len(actor.certificate - protected)
    word, events, counts, source_counts = [], [], Counter(), Counter()
    trials = 0
    tie_order = list(range(len(arcs)))
    if seed is not None:
        random.Random(seed+1).shuffle(tie_order)
    priority = {token: i for i, token in enumerate(tie_order)}
    limit = len(arcs) if max_steps is None else min(max_steps, len(arcs))
    while len(word) < limit:
        best = None
        for token in sorted(actor.certificate - protected):
            trial = copy.deepcopy(actor)
            before = trial.report().get("positive_discovery_record_visits", 0)
            trial.delete(token)
            trial.check()
            trials += 1
            assert trial.d == flat
            assert trial.es.level == levels and trial.es.parent == parents
            gain = trial.report()["positive_discovery_record_visits"] - before
            score = gain, -priority[token]
            if best is None or score > best[0]:
                best = score, token
        if best is None:
            break
        token = best[1]
        before = actor.report().get("positive_discovery_record_visits", 0)
        assert token in actor.certificate and token not in protected
        actor.delete(token)
        actor.check()
        gain = actor.report()["positive_discovery_record_visits"] - before
        assert gain == best[0][0]
        assert actor.d == flat
        assert actor.es.level == levels and actor.es.parent == parents
        assert all(actor.active[t] for t in protected)
        word.append(token)
        source = actor.last_capture_source
        if source is not None:
            target = actor.arcs[token][1]
            key = source, target, actor.last_capture_forbidden
            counts[key] += 1
            source_counts[source] += 1
            events.append(dict(deletion_index=len(word)-1, token=token,
                               external_arc=arcs[token], target=target,
                               source=source, forbidden=actor.last_capture_forbidden,
                               discovery=gain))
    row = actor.report()
    return dict(row, layers=layers, width=width, seed=seed, protected_rail=rail,
                arcs=arcs, word=word, protected=sorted(protected),
                initial_certificate=initial_certificate,
                initial_certificate_outside_protection=initial_outside,
                actual_ES_always_fixed=True, actual_D_always_flat=True,
                adversary_trial_count=trials, full_events=events,
                checker_max_same_source=max(source_counts.values(), default=0),
                checker_max_same_source_target_unit=max(counts.values(), default=0),
                remaining_certificate_outside_protection=len(actor.certificate-protected),
                word_complete=not bool(actor.certificate-protected),
                positive_discovery_ratio=row.get("positive_discovery_record_visits", 0)/
                                         (len(arcs)*len(vertices)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-steps", type=int)
    parser.add_argument("--seed-count", type=int, default=16)
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_fixed_tree_attack_results.json")
    args = parser.parse_args()
    cases = [attack(layers, width, args.max_steps)
             for layers, width in ((2, 3), (3, 3), (3, 4), (4, 4), (4, 5))]
    shuffled = [attack(layers, width, args.max_steps, 20261010+seed)
                for seed in range(args.seed_count)
                for layers, width in ((3, 3), (3, 4), (4, 4), (4, 5))]
    result = dict(scope="Native cache constructor; not weighted opaque-cut",
                  general_bound_closed=False, cases=cases, shuffled=shuffled)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    keys = ("layers", "width", "n", "m", "original_deletions", "forest_replacements",
            "positive_discovery_record_visits", "positive_discovery_ratio",
            "checker_max_same_source_target_unit", "word_complete")
    print(json.dumps(dict(status="PASS", cases=[{k: r.get(k, 0) for k in keys}
                                                for r in cases],
                          shuffled_cases=len(shuffled),
                          shuffled_full_queries=sum(r.get("forest_replacements", 0) for r in shuffled),
                          max_fixed_unit_rebuilds=max((r["checker_max_same_source_target_unit"]
                                                       for r in shuffled), default=0),
                          max_positive_discovery_ratio=max((r["positive_discovery_ratio"]
                                                            for r in shuffled), default=0)), indent=2))


if __name__ == "__main__":
    main()
