"""Legal delayed-side-feed attack: rank support versus exact pair length.

Native births/compression are unchanged. No protected certificate is fed
to live repair. Family optima and full-search charges are CHECKER facts.
Finite scaling is not an all-parameter theorem about generic birth ties.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from pathlib import Path
import json
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_level_rows import GatedRepair, RankGatedRepair
from dom_mincost_rank import check_queries


def delayed(t, eras, length, rank_only=False):
    assert t >= 2 and eras >= 1 and length >= 3
    tails = tuple(range(3, t+3))
    heads = tuple(range(t+3, t+eras+3))
    chain = tuple(range(t+eras+3, t+eras+length+3))
    vertices = tuple(range(t+eras+length+3))
    arcs = [(0, 1), (0, 2)]+[(0, v) for v in heads]+[(1, v) for v in heads]
    arcs += [(1, u) for u in tails]
    arcs += [(2, chain[0])]+list(zip(chain, chain[1:]))
    arcs += [(u, w) for w in tails for u in tails if u != w]
    arcs += [(chain[-1], u) for u in tails]+[(u, v) for v in heads for u in tails]
    actor = (RankGatedRepair if rank_only else GatedRepair)(vertices, arcs, 0)
    actor.check()
    old, word, census = dict(actor.d), [], []
    peak_side_feeds = sum(actor.arcs[e][0] == actor.index[chain[-1]] for e in actor.certificate)
    for external in heads:
        v = actor.index[external]
        choices = [next(e for e in actor.incoming[v] if actor.arcs[e][0] == actor.root)]
        era_start = actor.work["forest_replacements"]
        while choices:
            token = choices[0]
            before = actor.work["residual_positive_input_visits"]
            actor.delete(token)
            actor.check()
            check_queries(actor)
            assert actor.d == old
            assert actor.es.level[v] == 2 and actor.arcs[actor.es.parent[v]][0] == actor.index[1]
            if not rank_only:
                assert actor.last_minimum_answer == (actor.root, v, length+5)
            if actor.work["residual_positive_input_visits"] != before:
                delta = actor.work["residual_positive_input_visits"]-before
                # All tail dense rows precede the delayed source key.
                assert delta >= t*(t-1)
                census.append(dict(head=external, token=token, positive_input_visits=delta,
                                   source=actor.last_capture_source,
                                   forbidden=actor.last_capture_forbidden,
                                   true_pair_optimum=length+5))
            peak_side_feeds = max(peak_side_feeds,
                sum(actor.arcs[e][0] == actor.index[chain[-1]] for e in actor.certificate))
            word.append(token)
            live = [e for e in actor.incoming[v] if actor.active[e]
                    and actor.names[actor.arcs[e][0]-1] in tails]
            choices = sorted(e for e in actor.certificate if e in live) if len(live) > 1 else []
            if len(live) > 1:
                assert choices
        if rank_only:
            assert actor.work["forest_replacements"]-era_start <= 1
    assert len(word) == eras*t
    row = actor.report()
    return dict(row, t=t, eras=eras, length=length, rank_only=rank_only,
                word=word, full_census=census, actual_D_always_unchanged=True,
                full_context_optimum_constant=length+5,
                peak_certificate_long_side_feeds=peak_side_feeds,
                positive_discovery_ratio=row.get("positive_discovery_record_visits", 0)/
                                         (len(vertices)*len(arcs)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-t", type=int, default=12)
    parser.add_argument("--output", type=Path, default=ROOT / "dom/dom_delayed_minimum_results.json")
    args = parser.parse_args()
    rows = [delayed(t, t, max(t, 3), rank_only) for t in (2, 3, 4, 6, 8, 12, 16)
            if t <= args.max_t for rank_only in (False, True)]
    result = dict(general_bound_closed=False, generic_compressor_all_parameter_law_proved=False,
                  rows=rows)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n", encoding="utf-8")
    keys = ("t", "rank_only", "n", "m", "forest_replacements",
            "positive_discovery_record_visits", "positive_discovery_ratio",
            "peak_certificate_long_side_feeds")
    print(json.dumps(dict(status="PASS", rows=[{k:r.get(k,0) for k in keys} for r in rows]), indent=2))


if __name__ == "__main__":
    main()
