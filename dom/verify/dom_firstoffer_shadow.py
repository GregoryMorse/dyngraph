"""Legal source-shadow pump for the unchanged first-offer certificate policy.

This driver observes the existing producer. No alternative certificate,
extraction prefix, oracle feed, or future deletion word enters its updates.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter, deque
import json
from pathlib import Path
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0, str(ROOT))
sys.path.append(str(ROOT / 'lnf'))
from dom_frontier_wave import FrontierWave, NoOracle, audit_word


def layout(t, heads, graded=False):
    assert t >= 1 and heads >= 1
    first = 5
    riders = tuple(range(first, first + t))
    sources = tuple(range(first + t, first + 2*t))
    targets = tuple(range(first + 2*t, first + 3*t))
    key_count = 3*t-2 if graded else t
    ladder = tuple(range(first + 3*t, first + 3*t + key_count))
    keys = ladder[::3] if graded else ladder
    fan = tuple(range(first + 3*t + key_count, first + 3*t + key_count + heads))
    names = tuple(range(first + 3*t + key_count + heads))
    return names, riders, sources, targets, ladder, keys, fan


def family(t, heads, graded=False):
    names, riders, sources, targets, ladder, keys, fan = layout(t, heads, graded)
    hub = 4
    arcs = [(0, 1), (0, 2), (1, 3), (2, 3)]
    arcs += [(2, v) for v in (hub,) + riders + sources + targets + ladder + fan]
    arcs += [(3, hub)]
    arcs += ([(3, ladder[0])] + list(zip(ladder, ladder[1:])) if graded
             else [(3, k) for k in keys])
    arcs += list(zip(keys, sources))
    arcs += [(hub, v) for v in sources + targets + riders]
    arcs += [(s, v) for s in sources for v in targets]
    arcs += [(v, hub) for v in targets]
    arcs += [(z, v) for z in riders for v in fan]
    token = {edge: i for i, edge in enumerate(arcs)}
    word = [token[3, hub]] + [token[s, v]
        for i, s in enumerate(sources) for j, v in enumerate(targets)
        if (i, j) != (t-1, t-1)]
    assert len(names) == (6*t + heads + 3 if graded else 4*t + heads + 5)
    assert len(arcs) == t*t + t*heads + (14*t + heads + 2 if graded else 10*t + heads + 6)
    assert len(word) == t*t
    return names, arcs, word, fan


def prescribed_certificate(t, heads, phase, graded=False):
    """Closed first-offer induction, checked against the unchanged producer.

    phase=None is the initial hub entry. Otherwise (i,j) are zero-based
    coordinates of the next surviving matrix entry, including the kept last.
    This function is a checker: its edge set NEVER enters the producer.
    """
    hub = 4
    names, riders, sources, targets, ladder, keys, fan = layout(t, heads, graded)
    edges = {(0, 1), (0, 2), (1, 3), (2, 3)}
    edges.update((2, v) for v in (hub,)+riders+sources+targets+ladder+fan)
    edges.update([(3, ladder[0])] + list(zip(ladder, ladder[1:])) if graded
                 else [(3, k) for k in keys])
    edges.update((hub, z) for z in riders)
    edges.update((riders[0], v) for v in fan)
    if phase is None:
        edges.add((3, hub))
        edges.update((hub, v) for v in sources+targets)
    else:
        i, j = phase
        edges.add((targets[j], hub))
        edges.update((keys[k] if k <= i else hub, sources[k]) for k in range(t))
        edges.update((hub if k < j else sources[i], targets[k]) for k in range(t))
    assert len(edges) == 2*len(names)-4
    return edges


def red_distances(names, arcs, tokens, work):
    """Independent checker: actual shortest paths in the graph without B.

    In the graded family the two optimum paths must start at A and B,
    respectively. A shortest B-avoiding path plus B's direct star is
    therefore a minimum-length pair among minimum-overlap pairs.
    No distance or chosen arc from this routine enters the producer.
    """
    outgoing = {v: [] for v in names}
    for token in tokens:
        work['checker_red_input_tests'] += 1
        u, v = arcs[token]
        if u != 2 and v != 2:
            outgoing[u].append(v)
    distance, todo = {0: 0}, deque([0])
    while todo:
        u = todo.popleft()
        for v in outgoing[u]:
            work['checker_red_arc_tests'] += 1
            if v not in distance:
                distance[v] = distance[u]+1
                todo.append(v)
    return distance


class CountedFrontier(FrontierWave):
    """Counters only: every production decision delegates unchanged."""
    def __init__(self, names, arcs, fan):
        super().__init__(names, arcs)
        self.fan = {self.index[v] for v in fan}

    def star(self, head, category):
        if category == 'frontier_star' and head in self.fan:
            self.work['shadow_fan_star_heads'] += 1
            self.work['shadow_fan_star_tests'] += len(self.head_groups[head])
        return super().star(head, category)


def audit(t, heads, details=False, graded=False):
    names, arcs, word, fan = family(t, heads, graded)
    traps = Counter()
    with NoOracle(traps):
        actor = CountedFrontier(names, arcs, fan)
    actor.check()
    old = dict(actor.d)
    assert all(p == actor.root for v, p in old.items() if v != actor.root)
    fan_tokens = {e for e, (_, v) in enumerate(arcs) if v in fan}
    fixed_fan = actor.certificate & fan_tokens
    if graded:
        assert red_distances(names, arcs, range(len(arcs)), actor.work) == red_distances(
            names, arcs, actor.certificate, actor.work)
    phases = [None] + [(i, j) for i in range(t) for j in range(t)
                      if (i, j) != (t-1, t-1)]
    events = []
    for step, token in enumerate(word):
        assert {arcs[e] for e in actor.certificate} == prescribed_certificate(
            t, heads, phases[step], graded), (t, heads, step, 'before-phase')
        assert token in actor.certificate, (t, heads, step, arcs[token])
        before = actor.work['unrealized_frontier_mass']
        before_fan = actor.work['shadow_fan_star_tests']
        old_certificate = set(actor.certificate)
        with NoOracle(traps):
            actor.delete(token)
        # Observation AFTER the update; no selected token feeds production.
        actor.work['observer_certificate_insertions'] += len(actor.certificate-old_certificate)
        actor.work['observer_certificate_departures'] += len(old_certificate-actor.certificate)
        actor.check()
        assert actor.d == old
        assert actor.certificate & fan_tokens == fixed_fan
        assert actor.work['shadow_fan_star_tests'] - before_fan == heads*(t+1)
        next_phase = phases[step+1] if step+1 < len(phases) else (t-1, t-1)
        assert {arcs[e] for e in actor.certificate} == prescribed_certificate(
            t, heads, next_phase, graded), (t, heads, step, 'after-phase')
        if graded:
            actor.work['checker_red_activity_tests'] += len(arcs)
            assert red_distances(names, arcs,
                (e for e in range(len(arcs)) if actor.active[e]), actor.work) == red_distances(
                names, arcs, actor.certificate, actor.work), (t, heads, step, 'shortest-pair')
        if step == 0:
            event_mass = t*t + 7*t + heads*(t+1)
        else:
            i, j = phases[step]
            event_mass = heads*(t+1) + 5*t - 3*(i+1) + (j+1)*(t+2)
        assert actor.work['unrealized_frontier_mass'] - before == event_mass
        if details:
            events.append(dict(step=step, edge=arcs[token],
                false_mass=actor.work['unrealized_frontier_mass'] - before,
                fan_mass=actor.work['shadow_fan_star_tests'] - before_fan))
    row = actor.report()
    expected = heads*(t+1)*t*t + (t**4-t*t)//2 + 5*t**3 + 3*t
    assert row['unrealized_frontier_mass'] == expected, (t, heads, row, expected)
    assert row['shadow_fan_star_tests'] == heads*(t+1)*t*t
    assert row['shadow_fan_star_heads'] == heads*t*t
    assert row['observer_certificate_insertions'] == row['observer_certificate_departures'] == 3*t*t
    assert row['second_packet_tokens'] >= heads*(t+1)*t*t
    assert row['second_original_input_inspections'] == row['second_packet_tokens']
    assert row['certificate_hits'] == row['first_calls'] == row['second_calls'] == t*t
    assert row.get('true_parent_changes', 0) == row.get('true_depth_rise', 0) == 0
    assert row.get('realized_frontier_mass', 0) == 0
    assert traps['live_oracle_calls'] == 0
    replay = audit_word(names, arcs, word)
    for key in ('unrealized_frontier_mass', 'first_packet_tokens',
                'second_packet_tokens', 'certificate_hits'):
        assert replay.get(key, 0) == row.get(key, 0)
    return dict(t=t, heads=heads, graded=graded,
        selected_certificate_minimum_length_pairs_checked=graded,
        n=len(names), m=len(arcs), deletions=len(word),
        expected_unrealized_mass=expected, fan_mass=heads*(t+1)*t*t,
        density=expected/(len(names)*len(arcs)), native=row, replay=replay,
        live_oracle_calls=traps['live_oracle_calls'], events=events,
        original_arcs=arcs if details else [], word=word if details else [],
        phase_certificate_checks=2*len(word),
        certificate_insertions=3*t*t, selected_fan_tokens_unchanged=True,
        native_fan_packet_lower_bound=heads*(t+1)*t*t,
        unchanged_firstoffer_constructor_refuted=True,
        weighted_opaquecut_refuted=False, problem_bound_refuted=False,
        general_bound_closed=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes', default='1,2,3,4,6,8,12,16,24')
    parser.add_argument('--graded-sizes', default='1,2,4,8,12,16,24')
    parser.add_argument('--output', type=Path,
        default=ROOT / 'dom/dom_firstoffer_shadow_results.json')
    args = parser.parse_args()
    rows = [audit(t, t, details=t <= 4) for t in map(int, args.sizes.split(','))]
    asymmetric = [audit(t, h) for t, h in ((1, 5), (3, 1), (5, 2), (8, 13), (13, 4))]
    asymmetric.extend(audit(t, h, graded=True) for t, h in ((3, 1), (8, 13)))
    graded = [audit(t, t, details=t <= 4, graded=True)
              for t in map(int, args.graded_sizes.split(','))]
    result = dict(rows=rows, asymmetric=asymmetric, graded=graded, general_bound_closed=False,
        unchanged_firstoffer_constructor_refuted=True,
        weighted_opaquecut_refuted=False, problem_bound_refuted=False,
        certificate_policy='unchanged-dom_overlap_wave-strict-first-offer')
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + '\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', rows=[dict(t=r['t'], n=r['n'],
        m=r['m'], deletions=r['deletions'], false_mass=r['expected_unrealized_mass'],
        fan_mass=r['fan_mass'], density=r['density']) for r in rows],
        graded=[dict(t=r['t'], n=r['n'], m=r['m'], false_mass=r['expected_unrealized_mass'],
            shortest_pairs_checked=r['selected_certificate_minimum_length_pairs_checked'])
            for r in graded],
        observed_deletions=sum(r['deletions'] for r in rows+asymmetric+graded),
        general_bound_closed=False), indent=2))


if __name__ == '__main__':
    main()
