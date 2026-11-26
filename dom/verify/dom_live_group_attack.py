'''Legal simple protected-tree attack on eager LIVE-group fan scans.

The word is fixed by the layout, not chosen by a current truth oracle.
All real dominators, Gamma labels, primary TREE and fan descriptors stay
unchanged. Only the shared red support prefix rotates.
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
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT/'lnf'))
from dom_frontier_wave import NoOracle
from dom_live_group_packet import LiveGroupPacketWave, catalog_checker
from dom_retained_packet import checker, support_checker


def family(k, heads):
    assert k >= 3 and heads >= 1
    fan = tuple(range(3,3+heads))
    red = tuple(range(3+heads,3+heads+k))
    hub = 3+heads+k
    names = tuple(range(hub+1))
    redbank = red+(hub,)
    arcs = [(0,2),(0,1)]
    arcs += [(2,v) for v in fan+red+(hub,)]
    arcs += [(1,hub)]
    arcs += [(u,v) for u in redbank for v in redbank if u!=v]
    arcs += [(u,v) for u in red for v in fan]
    assert len(set(arcs)) == len(arcs)
    assert len(names) == heads+k+4
    assert len(arcs) == k*k+2*k+heads*k+heads+4
    token = {e:t for t,e in enumerate(arcs)}
    word = [token[hub,red[i]] for i in range(k-1)]
    marks = ['warm']*len(word)
    for j in range(1,(k-1)//2+1):
        source, c = red[k-2*j+1], k-2*j
        for f in fan:
            word.append(token[source,f])
            marks.append('fan-retire')
        for i in [c]+list(range(c-1)):
            word.append(token[source,red[i]])
            marks.append(('heavy',j,c))
        if c >= 2:
            next_source = red[c-1]
            for i in range(c,k-1,2):
                word.append(token[next_source,red[i]])
                marks.append('prune')
    assert len(set(word)) == len(word)
    expected = heads*sum((k-2*j)*(k-j+1) for j in range(1,(k-1)//2+1))
    return names,arcs,word,fan,red,hub,marks,expected


def audit(k, heads):
    names,arcs,word,fan,red,hub,marks,expected = family(k,heads)
    traps, events = Counter(), []
    with NoOracle(traps):
        actor = LiveGroupPacketWave(names,arcs)
    actor.watched_heads = frozenset(actor.index[v] for v in fan)
    gamma, dom, tree = dict(actor.gamma),dict(actor.d),actor.es.tree
    fan_points = [2*actor.index[f] for f in fan]
    q0 = 2*actor.index[red[0]]
    fan_drivers = {v:actor.driver[v] for v in fan_points}
    assert all(actor.gparent[v]==q0 for v in fan_points)
    assert all(p==actor.root for v,p in dom.items() if v!=actor.root)
    for t,mark in zip(word,marks):
        before = Counter(actor.work)
        with NoOracle(traps):
            actor.delete(t)
        # Every inspection below is checker/observation after answer fixing.
        checker(actor)
        support_checker(actor)
        catalog_checker(actor)
        assert actor.gamma == gamma and actor.d == dom and actor.es.tree == tree
        assert all(actor.driver[v]==fan_drivers[v] and actor.gparent[v]==q0 for v in fan_points)
        assert actor.work['packet_calls'] == 0
        delta = actor.work['watched_head_star_input_tests']-before['watched_head_star_input_tests']
        if isinstance(mark,tuple):
            assert delta == heads*(k-mark[1]+1), (k,heads,mark,arcs[t],delta)
        else:
            assert delta == 0, (k,heads,mark,arcs[t],delta)
        events.append(dict(token=t,mark=mark,fan_input=delta))
    assert actor.work['watched_head_star_input_tests'] == expected
    assert traps['live_oracle_calls'] == 0
    return dict(k=k,heads=heads,n=len(names),m=len(arcs),deletions=len(word),
                fan_input=expected,density=expected/(len(names)*len(arcs)),
                work=dict(actor.work),events=events,
                simple_graph=True,protected_primary_tree=True,
                all_labels_flat=True,fan_descriptors_unchanged=True,
                live_oracle_calls=0,general_bound_closed=False,
                problem_bound_refuted=False,weighted_opaquecut_refuted=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes',default='4,6,8,12,16,24,32')
    parser.add_argument('--output',type=Path,default=ROOT/'dom/dom_live_group_attack_results.json')
    args=parser.parse_args()
    rows=[audit(k,k) for k in map(int,args.sizes.split(','))]
    asym=[audit(k,h) for k,h in ((3,1),(5,7),(7,3),(10,13),(13,5))]
    result=dict(rows=rows,asymmetric=asym,
                producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                constructor_sha256=hashlib.sha256((ROOT/'dom/dom_live_group_packet.py').read_bytes()).hexdigest(),
                eager_live_group_bound_refuted=True,
                problem_bound_refuted=False,weighted_opaquecut_refuted=False,
                general_bound_closed=False)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',rows=[(r['k'],r['fan_input'],r['density']) for r in rows],
                         output=str(args.output),general_bound_closed=False)))


if __name__ == '__main__':
    main()
