"""Test a fresh-admission charge at the actual native positive query.

Post-answer diagnostics never select a live path or key. The adaptive
word selector is a separate adversary, allowed to trial-copy the actor;
only the selected genuine original deletion runs on the live prefix.
Finite runs test the proposed injection, NOT a global amortization.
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
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_static_certificate import NativeRankRepair
from dom_mincost_rank import check_queries
from dom_residual_rank import verify_charge


class AdmissionAuditRepair(NativeRankRepair):
    def run_query(self, v, tokens=None):
        # Diagnostic checkpoint of ACTUAL already-admitted original
        # state. It is not a truth solve or a producer input.
        before = frozenset(self.H) if tokens is None else None
        previous = getattr(self,"_checker_previous_full",None)
        unit, x = [],v
        if tokens is None:
            h = self.d[v]
            while x != h:
                token = self.es.parent[x]
                unit.append(token)
                x = self.arcs[token][0]
            context = h,v,tuple(reversed(unit))
            serial = self.work["es_parent_mutations"]
        answer = super().run_query(v,tokens)
        if tokens is None and answer.paths is not None:
            winning = {t for path in answer.paths for t in path}
            fresh = winning-before
            self.work["checker_positive_full_queries"] += 1
            self.work["checker_new_winning_path_tokens"] += len(fresh)
            if not fresh:
                self.work["checker_positive_full_no_fresh_pair"] += 1
                self.work["checker_positive_visits_without_fresh_pair"] += answer.work["input_visits"]
                if previous is not None:
                    self.work["checker_no_fresh_same_last_full_context"] += context == previous[0]
                    self.work["checker_no_fresh_no_ES_change_since_last_full"] += serial == previous[1]
            self._checker_previous_full = context,serial
            # Just one last record is retained; no source-by-head table
            # or history of path tuples belongs to this diagnostic actor.
            self.checker_last_full_record = dict(source=self.last_capture_source,
                target=v,unit=context[2],fresh_tokens=sorted(fresh),
                winning_tokens=sorted(winning),old_H_tokens=sorted(before),
                same_previous_full_context=previous is not None and context==previous[0],
                no_ES_change_since_previous_full=previous is not None and serial==previous[1])
        return answer


def protected_word(payload,seed):
    rng = random.Random(seed)
    ordinary = tuple(range(3,payload+3))
    vertices = tuple(range(payload+3))
    arcs = [(0,1),(0,2)]+[(1,v) for v in ordinary]
    pairs = set(arcs)
    for i,u in enumerate(ordinary):
        for v in (ordinary[(i+1)%payload],ordinary[(i-1)%payload]):
            if u!=v and (u,v) not in pairs:
                arcs.append((u,v))
                pairs.add((u,v))
    for u in ordinary:
        for v in ordinary:
            if u!=v and (u,v) not in pairs and rng.random()<.55:
                arcs.append((u,v))
                pairs.add((u,v))
    arcs.append((2,ordinary[0]))
    actor = AdmissionAuditRepair(vertices,arcs,0)
    actor.check()
    flat, word, trace, ledger = dict(actor.d), [], [], set()
    trials = 0
    while True:
        best = None
        for token in sorted(actor.certificate-{0,1}):
            trial = copy.deepcopy(actor)
            before = trial.report().get("positive_discovery_record_visits",0)
            trial.delete(token)
            trial.check()
            trials += 1
            if trial.d != flat:
                continue
            gain = trial.report()["positive_discovery_record_visits"]-before
            # Specifically prefer violating the fresh-winning-token
            # hypothesis; everything here belongs to the ADVERSARY.
            nofresh = trial.work["checker_positive_full_no_fresh_pair"]-actor.work["checker_positive_full_no_fresh_pair"]
            score = nofresh,gain,-token
            if best is None or score>best[0]:
                best = score,token
        if best is None:
            break
        score,token = best
        before = actor.report().get("positive_discovery_record_visits",0)
        prior_empty = actor.work["checker_positive_full_no_fresh_pair"]
        assert token in actor.certificate
        actor.delete(token)
        actor.check()
        verify_charge(actor,ledger)
        check_queries(actor)
        assert actor.d == flat and actor.active[0] and actor.active[1]
        gain = actor.report()["positive_discovery_record_visits"]-before
        nofresh = actor.work["checker_positive_full_no_fresh_pair"]-prior_empty
        assert (nofresh,gain,-token) == score
        word.append(token)
        trace.append(dict(token=token,discovery=gain,no_fresh_winning_token=nofresh,
            checker_full_record=(actor.checker_last_full_record if nofresh else None)))
    return dict(actor.report(),payload=payload,seed=seed,arcs=arcs,word=word,
                trace=trace,adversary_trials=trials,actual_D_always_flat=True,
                general_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-payload",type=int,default=10)
    parser.add_argument("--seeds",type=int,default=4)
    parser.add_argument("--output",type=Path,default=ROOT / "dom/dom_positive_admission_results.json")
    args = parser.parse_args()
    rows = [protected_word(p,20261016+19*s+p)
            for p in (4,6,8,10) if p<=args.max_payload for s in range(args.seeds)]
    if args.max_payload>=6 and args.seeds>=1:
        guard = next(r for r in rows if r["seed"]==20261022)
        assert tuple(guard.get(k,0) for k in ("checker_positive_full_queries",
            "checker_positive_full_no_fresh_pair","residual_positive_input_visits",
            "positive_discovery_record_visits")) == (2,1,39,69)
        hit = next(t for t in guard["trace"] if t["no_fresh_winning_token"])
        assert hit["token"]==29 and hit["checker_full_record"]["fresh_tokens"]==[]
        assert set(hit["checker_full_record"]["winning_tokens"]) <= set(hit["checker_full_record"]["old_H_tokens"])
    result = dict(rows=rows,general_bound_closed=False,
                  fresh_pair_necessity_refuted=any(r.get("checker_positive_full_no_fresh_pair",0) for r in rows))
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    keys = ("payload","seed","n","m","residual_positive_input_visits",
            "positive_discovery_record_visits","checker_positive_full_queries",
            "checker_positive_full_no_fresh_pair","checker_new_winning_path_tokens")
    print(json.dumps(dict(status="PASS",rows=[{k:r.get(k,0) for k in keys} for r in rows],
                         fresh_pair_necessity_refuted=result["fresh_pair_necessity_refuted"]),indent=2))


if __name__ == "__main__":
    main()
