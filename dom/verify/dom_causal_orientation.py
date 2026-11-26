"""SLOW global charge audit; NOT a dominator producer or a change feed.

For each tested original group g, form the multigraph of genuine deleted
arcs causing residual U inspections of g. A bounded-capacity orientation
would inject all U into O(Gn) (group, endpoint, capacity-slot) credits.
The capacity bound is a HYPOTHESIS. Individual head/tail caps are already
false. Distinct-deletion capacity is reported separately: the four-scan
lemma prices up to four repeated phase inspections at one deletion.
Matching is post-answer research work, never read by the producer.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
import copy
import hashlib
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from dom_causal_incidence_audit import ObservedHeadTarget, audit
from dom_closure_decision import reverse_chain
from dom_frontier_wave import NoOracle
from dom_retained_packet import checker, support_checker
from dom_live_group_packet import catalog_checker


def orient(pairs, capacity, work):
    """Exact bipartite matching with endpoint capacity; return a Hall cut."""
    owners, assigned = defaultdict(set), {}
    missing = object()
    for current in range(len(pairs)):
        queue, reached_e, reached_v = deque([current]), {current}, {}
        free = missing
        while queue and free is missing:
            e = queue.popleft()
            work['orientation_event_visits'] += 1
            for v in dict.fromkeys(pairs[e]):
                work['orientation_endpoint_visits'] += 1
                if v in reached_v:
                    continue
                reached_v[v] = e
                if len(owners[v]) < capacity:
                    free = v
                    break
                for previous in sorted(owners[v]):
                    if previous not in reached_e:
                        reached_e.add(previous)
                        queue.append(previous)
        if free is missing:
            vertices = set(reached_v)
            internal = [i for i in range(current+1)
                        if all(v in vertices for v in pairs[i])]
            assert len(internal) > capacity*len(vertices)
            return None, dict(vertices=list(reached_v), events=internal,
                              internal=len(internal), capacity=capacity,
                              capacity_mass=capacity*len(vertices))
        while True:
            e = reached_v[free]
            old = assigned.get(e,missing)
            if old is not missing:
                owners[old].remove(e)
            owners[free].add(e)
            assigned[e] = free
            work['orientation_assignment_writes'] += 1
            if old is missing:
                break
            free = old
    assert len(assigned) == len(pairs)
    assert all(assigned[i] in pairs[i] for i in assigned)
    assert all(len(es) <= capacity for es in owners.values())
    return assigned, None


def minimum_capacity(pairs, work):
    if not pairs:
        return 0, None
    capacity, last_cut = 1, None
    while True:
        assignment, cut = orient(pairs, capacity, work)
        if assignment is not None:
            break
        last_cut, capacity = cut, 2*capacity
    low, high = capacity//2+1 if capacity > 1 else 1, capacity
    while low < high:
        mid = (low+high)//2
        assignment, cut = orient(pairs, mid, work)
        if assignment is None:
            last_cut, low = cut, mid+1
        else:
            high = mid
    if low > 1:
        assignment, last_cut = orient(pairs, low-1, work)
        assert assignment is None
    return low, last_cut


def causal_components(pairs):
    adjacency = defaultdict(list)
    for i,(u,v) in enumerate(pairs):
        adjacency[u].append((i,v))
        adjacency[v].append((i,u))
    seen, result = set(), []
    for start in adjacency:
        if start in seen:
            continue
        seen.add(start)
        vertices, edges, todo = [start],set(),[start]
        for v in todo:
            for i,u in adjacency[v]:
                edges.add(i)
                if u not in seen:
                    seen.add(u)
                    vertices.append(u)
                    todo.append(u)
        result.append(dict(vertices=len(vertices), edges=len(edges),
                           independent_cycles=len(edges)-len(vertices)+1))
    return result


def matching_guards(work):
    fixtures = [([(0,1)],1), ([(None,0)],1),
                ([(0,1)]*3,2), ([(0,1),(1,2),(2,0)],1),
                ([(u,v) for u in range(5) for v in range(5) if u!=v],4)]
    for pairs,expected in fixtures:
        actual,_ = minimum_capacity(pairs,work)
        assert actual == expected
    # Independently verify matching against every Hall subset on small
    # multigraphs, including loops and repeated phase incidences.
    guard_rng = random.Random(20261095)
    for _ in range(100):
        n = guard_rng.randrange(1,6)
        pairs = [(guard_rng.randrange(n),guard_rng.randrange(n))
                 for _ in range(guard_rng.randrange(1,15))]
        hall = 0
        for mask in range(1,1<<n):
            size = mask.bit_count()
            inside = sum(bool(mask&(1<<u)) and bool(mask&(1<<v)) for u,v in pairs)
            hall = max(hall,(inside+size-1)//size)
        actual,_ = minimum_capacity(pairs,work)
        assert actual == hall
    return dict(fixtures=len(fixtures),exhaustive_hall_words=100)


def summarize(row, work):
    histories = defaultdict(list)
    for e in row['events']:
        histories[e['group']].append((e['causal_tail'], e['causal_head']))
    results = []
    for g, pairs in histories.items():
        capacity, cut = minimum_capacity(pairs, work)
        # Every inspection-producing deletion is a LAST group death.
        # Thus equal ordered endpoints here mean repeated phases of the
        # same deletion, never a newly deleted copy of the same live group.
        distinct = list(dict.fromkeys(pairs))
        assert max(Counter(pairs).values()) <= 4
        simple_capacity, simple_cut = minimum_capacity(distinct,work)
        results.append(dict(group=g, inspections=len(pairs), capacity=capacity,
                            endpoints=pairs, cut_below=cut,
                            distinct_deletions=len(distinct),
                            distinct_capacity=simple_capacity,
                            distinct_cut_below=simple_cut,
                            distinct_components=causal_components(distinct)))
    results.sort(key=lambda r:(-r['distinct_capacity'], -r['capacity'],
                               -r['inspections'], r['group']))
    return dict(U=row['U'], groups=len(histories),
                maximum_capacity=max((r['capacity'] for r in results), default=0),
                maximum_distinct_capacity=max((r['distinct_capacity'] for r in results),default=0),
                cyclic_record_count=sum(any(c['independent_cycles']>0
                    for c in r['distinct_components']) for r in results),
                max_component_cycles=max((c['independent_cycles']
                    for r in results for c in r['distinct_components']),default=0),
                records=results[:4])


def protected_family(n, rng):
    """Known independent secret tree protects flat D, NOT given to actor."""
    names = tuple(range(n))
    model = list(range(3,n))
    primary = [(0,1),(0,2)]+[(2,v) for v in model]
    red = [(u,v) for u in model for v in model if u != v and rng.random()<.55]
    red += [(1,v) for v in model if rng.random()<.2]
    rng.shuffle(red)
    order = model[:]
    rng.shuffle(order)
    secret = [(1,order[0])]
    for i,v in enumerate(order[1:],1):
        secret.append((rng.choice(order[:i]),v))
    arcs = list(dict.fromkeys(primary+red+secret))
    protected = {arcs.index(e) for e in primary+secret}
    return names, arcs, protected


def trial_residual(actor, old_gamma, old_driver, old_distance, token, work):
    """Post-answer adversary classifier; NEVER an input to actor.delete."""
    tail,head = actor.arcs[token]
    unpaid = set()
    for h in {h for h,g in actor.observed_reads}:
        work['adversary_classification_heads'] += 1
        p = 2*h
        if actor.gamma[p] > old_gamma[p] or h == head:
            continue
        previous = old_driver[p][0]//2
        if 2*previous+1 not in actor.gamma:
            continue
        v = previous
        while v is not None and v != h:
            v = actor.d.get(v)
            work['adversary_classification_dom_steps'] += 1
        if v == h or actor.es.distance[h] > old_distance[h]:
            continue
        unpaid.add(h)
    return [(g,actor.names[tail],actor.names[head])
            for h,g in actor.observed_reads if h in unpaid]


def adversary(n, rng, budget, work, varying=False):
    names, arcs, protected = protected_family(n,rng)
    traps = Counter()
    with NoOracle(traps):
        actor = ObservedHeadTarget(names,arcs,0)
    flat, levels, tree = dict(actor.gamma), dict(actor.es.distance), actor.es.tree
    model = list(range(3,n))
    def depth(v):
        q, count = 2*actor.index[v], 0
        while q != 0:
            q = actor.gparent[q]
            count += 1
            work['adversary_target_depth_steps'] += 1
        return count
    target = max(model, key=lambda v:(depth(v), rng.random()))
    focus = actor.owner[arcs.index((2,target))]
    if varying:
        # Keep reachability, not the current ES tree or the dominator tree.
        # The secret second tree remains adversary-only. Other initial
        # primary spokes may now disappear and induce legal ES splices.
        protected -= {arcs.index((2,v)) for v in model if v != target}
        protected.add(arcs.index((2,target)))
    pairs, word, trials = [], [], 0
    while True:
        candidates = sorted(actor.certificate-protected)
        if not candidates or trials+len(candidates) > budget:
            break
        best = None
        for t in candidates:
            trial = copy.deepcopy(actor)
            work['adversary_full_state_clones'] += 1
            before = trial.work['catalog_live_group_yields']
            with NoOracle(traps):
                trial.delete(t)
            trials += 1
            work['adversary_trial_updates'] += 1
            work['adversary_trial_star_inspections'] += (
                trial.work['catalog_live_group_yields']-before)
            if varying:
                residual = trial_residual(trial,actor.gamma,actor.driver,
                                          actor.es.distance,t,work)
            else:
                assert trial.gamma == flat and trial.es.distance == levels
                assert trial.es.tree == tree
                tail, head = trial.arcs[t]
                residual = [(g,trial.names[tail],trial.names[head])
                            for h,g in trial.observed_reads if h != head]
            additions = [(u,v) for g,u,v in residual if g == focus]
            distinct = list(dict.fromkeys(pairs+additions))
            capacity, _ = minimum_capacity(distinct,work)
            components = causal_components(distinct)
            cycles = max((c['independent_cycles'] for c in components),default=0)
            # Target genuinely new causal incidences, not the separately
            # priced root/interior/retry/packet phases of one deletion.
            score = (capacity,cycles,len(distinct),len(additions),len(residual),-t)
            if best is None or score > best[0]:
                best = score,t,trial,additions
        _,t,actor,additions = best
        word.append(t)
        pairs.extend(additions)
        checker(actor)
        support_checker(actor)
        catalog_checker(actor)
    assert traps['live_oracle_calls'] == 0
    # Independently replay the chosen legal word. Classification is after answers.
    row,*_ = audit(names,arcs,word,flat=not varying,
                  fixed_tree=not varying,details=True)
    actual = [(e['causal_tail'],e['causal_head']) for e in row['events']
              if e['group'] == focus]
    assert actual == pairs
    return dict(n=n, names=names, arcs=arcs, word=word, protected=sorted(protected),
                target=target, focus=focus, trials=trials,tree_changes_allowed=varying,
                stopped_on_trial_budget=bool(actor.certificate-protected),
                summary=summarize(row,work))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--random',type=int,default=100)
    p.add_argument('--adversarial',type=int,default=20)
    p.add_argument('--varying',type=int,default=20)
    p.add_argument('--trial-budget',type=int,default=2000)
    p.add_argument('--max-n',type=int,default=16)
    p.add_argument('--seed',type=int,default=20261093)
    p.add_argument('--sizes',default='2,4,8,12')
    p.add_argument('--output',type=Path,default=HERE/'dom_causal_orientation_results.json')
    args = p.parse_args()
    work,rng,rows = Counter(),random.Random(args.seed),[]
    guards = matching_guards(work)
    from dom_firstoffer_shadow import family as shadow
    from dom_live_group_attack import family as comb
    for k in map(int,args.sizes.split(',')):
        for kind,family in (('chain',reverse_chain),('shadow',shadow)):
            names,arcs,word,*_=family(k,k)
            row,*_=audit(names,arcs,word,flat=True,fixed_tree=True,details=True)
            rows.append(dict(kind=kind,k=k,summary=summarize(row,work)))
        if k>=3:
            names,arcs,word,*_=comb(k,k)
            row,*_=audit(names,arcs,word,flat=True,fixed_tree=True,details=True)
            rows.append(dict(kind='comb',k=k,summary=summarize(row,work)))
    random_rows,random_deletions,random_counts = [],0,Counter()
    for i in range(args.random):
        n = rng.randrange(3,args.max_n+1)
        names = tuple(range(n))
        arcs = [(u,v) for u in names for v in names if rng.random()<.3]
        word = list(range(len(arcs)))
        rng.shuffle(word)
        row,*_=audit(names,arcs,word,details=True)
        random_deletions += len(word)
        summary = summarize(row,work)
        random_counts['cyclic_records'] += summary['cyclic_record_count']
        random_counts['cyclic_words'] += bool(summary['cyclic_record_count'])
        if summary['maximum_capacity']>1 or summary['cyclic_record_count']:
            random_rows.append(dict(word_id=i,names=names,arcs=arcs,word=word,summary=summary))
    attacks = [adversary(rng.randrange(8,args.max_n+1),rng,args.trial_budget,work)
               for _ in range(args.adversarial)]
    attacks += [adversary(rng.randrange(8,args.max_n+1),rng,args.trial_budget,
                         work,varying=True) for _ in range(args.varying)]
    maximum = max([r['summary']['maximum_capacity'] for r in rows+random_rows+attacks]+[0])
    simple_maximum = max([r['summary']['maximum_distinct_capacity']
                         for r in rows+random_rows+attacks]+[0])
    files = ('dom_causal_orientation.py','dom_causal_incidence_audit.py',
             'dom_closure_decision.py','dom_head_target_packet.py',
             'dom_retained_offer.py','dom_sparse_support_packet.py',
             'dom_stable_certificate_packet.py','dom_overlap_wave.py')
    result = dict(seed=args.seed,random_words=args.random,random_deletions=random_deletions,
                  stock_rows=rows,random_nonsimple_orientation_rows=random_rows,
                  random_cycle_counts=dict(random_counts),
                  attacks=attacks,work=dict(work),maximum_capacity=maximum,
                  matching_guards=guards,
                  maximum_distinct_capacity=simple_maximum,
                  observer_is_slow=True,producer_changed=False,
                  endpoint_orientation_bound_proved=False,general_bound_closed=False,
                  source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in files})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',random_words=args.random,
                          random_deletions=random_deletions,adversarial_words=len(attacks),
                          trial_updates=work['adversary_trial_updates'],
                          maximum_capacity=maximum,
                          maximum_distinct_capacity=simple_maximum,
                          general_bound_closed=False,
                          output=str(args.output))))


if __name__ == '__main__':
    main()
