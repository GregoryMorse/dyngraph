"""All-parameter guard: valid sparse certificates alone do not price frontiers.

This changes ONLY the certificate selection policy, not the two-wave repair.
The bad policy chooses a canonical A-side DFS tree plus a B-side star when
their original paths prove that all family vertices have only ROOT as a
proper dominator. Otherwise it retains the ordinary native wave certificate.
No checker answer, arbitrary extraction prefix, or future deletion enters
the live constructor. The ordinary strict-first-offer policy is replayed
on the SAME original graph and word and is not claimed refuted.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import FrontierWave, NoOracle, audit_word


def family(size, fan):
    assert size >= 3 and fan >= 1
    core = tuple(range(3, size+3))
    sinks = tuple(range(size+3, size+fan+3))
    names = tuple(range(size+fan+3))
    arcs = [(0,1), (0,2), (1,core[0])]
    arcs += [(2,v) for v in core+sinks]
    arcs += [(u,v) for u in core for v in core if u != v]
    arcs += [(u,v) for u in core for v in sinks]
    tokens = {edge:t for t,edge in enumerate(arcs)}
    word = [tokens[core[i],core[j]]
            for i in range(size-2) for j in range(size-1,i+1,-1)]
    assert len(arcs) == size*size+size*fan+fan+3
    assert len(word) == (size-1)*(size-2)//2
    return names, arcs, word


class DfsCertificateFrontier(FrontierWave):
    """An honest but bad sparse-certificate policy on the named family."""
    def __init__(self, size, fan, names, arcs):
        self.family_size, self.family_fan = size, fan
        super().__init__(names, arcs)

    def compile(self, tokens, category):
        tokens = tuple(tokens)
        depth, parents, native = super().compile(tokens, category)
        # ROOT-only dominance is a NATIVE answer, not a checker read.
        all_root = True
        for v,p in parents.items():
            self.work['dfs_policy_parent_tests'] += 1
            if v != self.root and p != self.root:
                all_root = False
                break
        if not all_root:
            return depth, parents, native
        a, b = self.index[1], self.index[2]
        core = {self.index[v] for v in range(3,self.family_size+3)}
        sinks = {self.index[v] for v in range(self.family_size+3,
                                            self.family_size+self.family_fan+3)}
        targets = core|sinks
        groups, outgoing = {}, {v:[] for v in self.vertices}
        for token in tokens:
            u,v = self.arcs[token]
            groups[u,v] = token
            outgoing[u].append(token)
            self.work['dfs_policy_packet_inspections'] += 1
        blue_pairs = [(self.root,a),(self.root,b)]+[(b,v) for v in targets]
        if any(pair not in groups for pair in blue_pairs):
            return depth, parents, native
        for u in outgoing:
            outgoing[u].sort(key=lambda t: (
                self.arcs[t][1] not in core, -self.arcs[t][1]))
            self.work['dfs_policy_sorted_slots'] += len(outgoing[u])
        seen, red, stack = {a}, set(), [(a,0)]
        while stack:
            u, pos = stack[-1]
            if pos == len(outgoing[u]):
                stack.pop()
                continue
            stack[-1] = u,pos+1
            token = outgoing[u][pos]
            v = self.arcs[token][1]
            self.work['dfs_policy_arc_tests'] += 1
            if v not in seen and v in targets:
                seen.add(v)
                red.add(token)
                stack.append((v,0))
        if not targets <= seen:
            return depth, parents, native
        # Red paths avoid B. Blue paths avoid A and every interior core
        # vertex. They intersect only at ROOT and their final vertex.
        certificate = red | {groups[pair] for pair in blue_pairs}
        assert len(certificate) <= 2*(len(parents)-1)
        self.work['dfs_policy_selected'] += 1
        return depth, parents, certificate


def audit(size, fan):
    names, arcs, word = family(size,fan)
    traps = Counter()
    with NoOracle(traps):
        actor = DfsCertificateFrontier(size,fan,names,arcs)
    actor.check()
    initial = dict(actor.d)
    for token in word:
        # Every event is an ACTUAL current-certificate loss.
        assert token in actor.certificate
        with NoOracle(traps):
            actor.delete(token)
        actor.check()
        assert actor.d == initial
    row = actor.report()
    delta = (size-1)*(size-2)//2
    expected = fan*(size+1)*delta + size*(size-2)*(size-1)*(2*size-3)//6
    assert row['unrealized_frontier_mass'] == expected
    assert row.get('realized_frontier_mass',0) == 0
    assert row.get('true_parent_changes',0) == 0
    assert row['first_calls'] == row['second_calls'] == delta
    assert row['frontier_star_group_tests'] == expected
    assert traps['live_oracle_calls'] == 0
    ordinary = audit_word(names,arcs,word)
    return dict(n=len(names),m=len(arcs),size=size,fan=fan,
        deletions=delta,expected_unrealized=expected,bad_policy=row,
        ordinary_policy=ordinary,ordinary_policy_refuted=False,
        scope='certificate-choice-uniform-mass-bound-refuted',
        bad_density=expected/(len(names)*len(arcs)),
        ordinary_density=ordinary.get('unrealized_frontier_mass',0)/(len(names)*len(arcs)),
        live_oracle_calls=traps['live_oracle_calls'],
        general_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes',default='4,8,12,16,24')
    parser.add_argument('--output',type=Path,
                        default=ROOT/'dom/dom_frontier_policy_attack_results.json')
    args = parser.parse_args()
    rows = [audit(t,t) for t in map(int,args.sizes.split(','))]
    result = dict(rows=rows,all_parameter_bad_policy_refuted=True,
                  ordinary_policy_refuted=False,general_bound_closed=False)
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=[dict(
        t=row['size'],deletions=row['deletions'],
        bad_unrealized=row['expected_unrealized'],bad_density=row['bad_density'],
        ordinary_density=row['ordinary_density']) for row in rows],
        ordinary_policy_refuted=False,general_bound_closed=False),indent=2))


if __name__ == '__main__':
    main()
