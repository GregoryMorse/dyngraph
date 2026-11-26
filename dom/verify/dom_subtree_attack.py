'''Counted SLOW legal-word search against subtree-priority retained repair.

The search clones the native producer and deletes actual live selected
Original drivers. It NEVER resets a certificate or supplies a truth feed.
A protected TREE and hub entry are never deleted. The optional cycle
guard preserves flat labels structurally; otherwise a native trial's
finished labels determine whether the adversary keeps that deletion.
That is SLOW word discovery, not a truth input to the live producer.
The selected word is then replayed with independent post-answer checkers.
No running-time bound for this search or the general producer is claimed.
'''
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import copy
import hashlib
import json
from pathlib import Path
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT/'lnf'))
from dom_frontier_wave import NoOracle
from dom_live_group_packet import catalog_checker
from dom_retained_packet import checker, support_checker
from dom_support_mass_packet import SupportMassPacketWave, run


def family(k,heads,ballast,guard):
    assert k>=3 and heads>=1 and ballast>=0
    fan=tuple(range(3,3+heads))
    red=tuple(range(3+heads,3+heads+k))
    hub=3+heads+k
    names=list(range(hub+1))
    bank=red+(hub,)
    arcs=[(0,2),(0,1)]
    arcs += [(2,v) for v in fan+bank]
    arcs += [(1,hub)]
    arcs += [(u,v) for u in bank for v in bank if u!=v]
    arcs += [(u,f) for u in red for f in fan]
    for f in fan:
        previous=f
        for _ in range(ballast):
            v=len(names)
            names.append(v)
            arcs.append((previous,v))
            previous=v
    token={e:t for t,e in enumerate(arcs)}
    protected={(red[i],red[(i+1)%k]) for i in range(k)} if guard=='cycle' else set()
    protected.update((red[0],f) for f in fan)
    protected.add((hub,red[-1]))
    return tuple(names),arcs,fan,red,hub,{token[e] for e in protected}


def entries(value,seen=None):
    '''Count actual container/attribute entries walked before each clone.'''
    if seen is None:
        seen=set()
    identity=id(value)
    if identity in seen:
        return 0
    seen.add(identity)
    if isinstance(value,dict):
        return 2*len(value)+sum(entries(v,seen) for v in value.values())
    if isinstance(value,(tuple,list,set,frozenset)):
        return len(value)+sum(entries(v,seen) for v in value)
    if hasattr(value,'__dict__'):
        return entries(value.__dict__,seen)
    return 0


def fan_depth(actor,points):
    depth={0:0}
    for start in points:
        path=[]
        v=start
        while v not in depth:
            path.append(v)
            v=actor.gparent[v]
        for v in reversed(path):
            depth[v]=depth[actor.gparent[v]]+1
    return sum(depth[v] for v in points)


def search(k,heads,ballast,warm,policy,guard):
    names,arcs,fan,red,hub,protected=family(k,heads,ballast,guard)
    traps,work,word,events=Counter(),Counter(),[],[]
    with NoOracle(traps):
        actor=SupportMassPacketWave(names,arcs)
    protected.update(actor.es.tree_token.values())
    actor.watched_heads=frozenset(actor.index[f] for f in fan)
    points=tuple(2*actor.index[f] for f in fan)
    gamma,dom,tree=dict(actor.gamma),dict(actor.d),actor.es.tree
    tokens={e:t for t,e in enumerate(arcs)}
    warm_ids=list(range(k-1))
    if warm=='reverse':
        warm_ids.reverse()
    elif warm=='none':
        warm_ids=[]
    for i in warm_ids:
        t=tokens[hub,red[i]]
        before=Counter(actor.work)
        with NoOracle(traps):
            actor.delete(t)
        word.append(t)
        events.append(dict(token=t,phase='warm',
                           fan_input=actor.work['watched_head_star_input_tests']-before['watched_head_star_input_tests']))
        assert actor.gamma==gamma and actor.d==dom and actor.es.tree==tree
    heads_set={actor.index[v] for v in red}
    while True:
        candidates=sorted({driver[3][1] for v,driver in actor.driver.items()
                           if v%2==0 and v//2 in heads_set
                           and driver[3][0]=='arc' and driver[3][1] not in protected})
        if not candidates:
            break
        best=None
        old_depth=fan_depth(actor,points)
        for t in candidates:
            assert actor.es.active[t]
            work['search_clone_entry_inspections'] += entries(actor)
            trial=copy.deepcopy(actor)
            before=Counter(trial.work)
            with NoOracle(traps):
                trial.delete(t)
            work['search_candidate_deletions'] += 1
            work['search_candidate_star_input'] += trial.work['catalog_live_group_yields']-before['catalog_live_group_yields']
            assert trial.es.tree==tree
            if trial.gamma!=gamma or trial.d!=dom:
                assert guard=='flat'
                work['search_rejected_label_changes'] += 1
                continue
            fan_input=trial.work['watched_head_star_input_tests']-before['watched_head_star_input_tests']
            reset=old_depth-fan_depth(trial,points)
            star=trial.work['catalog_live_group_yields']-before['catalog_live_group_yields']
            score=(fan_input,reset,star,-t) if policy=='fan' else (reset,fan_input,star,-t)
            if best is None or score>best[0]:
                best=(score,t,trial,fan_input,reset,star)
        if best is None:
            break
        _,t,actor,paid,reset,star=best
        word.append(t)
        events.append(dict(token=t,phase='search',fan_input=paid,depth_reset=reset,star_input=star))
        work['search_selected_deletions'] += 1
        work['search_selected_fan_input'] += paid
        assert len(word)==len(set(word)) and len(word)<=len(arcs)
    # Independent checkers only now, AFTER the adversary's word is fixed.
    row=run(names,arcs,word,watched=fan,actor_class=SupportMassPacketWave)
    assert row['work'].get('watched_head_star_input_tests',0)==sum(e['fan_input'] for e in events)
    assert traps['live_oracle_calls']==0
    return dict(k=k,heads=heads,ballast=ballast,warm=warm,policy=policy,guard=guard,
                n=len(names),m=len(arcs),names=names,arcs=arcs,word=word,
                events=events,search_work=dict(work),producer=row,
                fan_input=row['work'].get('watched_head_star_input_tests',0),
                density=row['work'].get('watched_head_star_input_tests',0)/(len(names)*len(arcs)),
                simple_graph=True,protected_primary_tree=True,
                protected_red_cycle=guard=='cycle',
                flat_acceptance_uses_finished_trial=guard=='flat',
                all_labels_flat=True,live_oracle_calls=0,
                general_bound_closed=False,general_conjecture_refuted=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes',default='4,6,8,12')
    parser.add_argument('--ballast',type=int,default=1)
    parser.add_argument('--warm',default='forward,reverse,none')
    parser.add_argument('--policies',default='fan,reset')
    parser.add_argument('--guard',choices=('cycle','flat'),default='flat')
    parser.add_argument('--output',type=Path,default=ROOT/'dom/dom_subtree_attack_results.json')
    args=parser.parse_args()
    rows=[]
    for k in map(int,args.sizes.split(',')):
        for warm in args.warm.split(','):
            for policy in args.policies.split(','):
                rows.append(search(k,k,args.ballast,warm,policy,args.guard))
    result=dict(rows=rows,producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                actor_sha256=hashlib.sha256((ROOT/'dom/dom_support_mass_packet.py').read_bytes()).hexdigest(),
                slow_search=True,general_bound_closed=False,general_conjecture_refuted=False)
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',
                         rows=[(r['k'],r['warm'],r['policy'],len(r['word']),r['fan_input'],r['density']) for r in rows],
                         output=str(args.output),general_bound_closed=False)))


if __name__=='__main__':
    main()
