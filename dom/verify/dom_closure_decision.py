"""Focused decision guards for the dominator research reset.

The unchanged native producer fixes every answer before these SLOW
observers/checkers run. This program is not an efficient change feed,
and neither its histograms nor its reference dominator solves are fed
back to the producer. It establishes only the explicitly scoped guards.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from dom_causal_incidence_audit import audit, shadow_law
from dom_frontier_wave import NoOracle
from dom_head_target_packet import HeadTargetPacketWave
from dom_research_reset import Work, exact_dominators


def reverse_chain(k, heads):
    """Actual deletions all enter v; all true D/Gamma/primary T stay flat.

    IDs and original incidence order are part of the native-policy guard.
    The red route rises h0->...->hk, while the initially selected route
    descends from hk. Incoming v entries are deleted in that rising order.
    """
    assert k >= 2 and heads >= 1
    fan = tuple(range(6, heads + 6))
    hubs = tuple(heads + k + 5 - i for i in range(k)) + (5,)
    q = heads + k + 6
    names = tuple(range(q + 1))
    arcs = [(0, 1), (0, 2)]
    arcs.extend((2, x) for x in (3, q, 4) + hubs + fan)
    arcs.extend([(1, 3), (1, q), (3, 4), (4, hubs[-1])])
    arcs.extend((hubs[i], hubs[i-1]) for i in range(1, k+1))
    arcs.extend((hubs[i], hubs[i+1]) for i in range(k))
    arcs.append((q, hubs[0]))
    arcs.extend((x, 4) for x in hubs)
    arcs.extend((x, f) for x in hubs for f in fan)
    word = [arcs.index((3, 4))]
    word.extend(arcs.index((hubs[i], 4)) for i in range(k))
    assert len(arcs) == heads * (k+2) + 4*k + 12
    assert len(names) == k + heads + 7
    assert len(set(arcs)) == len(arcs)
    return names, arcs, word, fan, hubs


def check_chain_certificate_trace(names, arcs, word, fan, hubs):
    """Independent native replay checks every induction-state driver.

    Expected fields are checked only after an answer; they never choose
    a native relaxation, incoming group, or grounding order.
    """
    traps = Counter()
    with NoOracle(traps):
        actor = HeadTargetPacketWave(names, arcs, 0)
    k = len(hubs)-1
    q = len(names)-1
    checked = 0

    def driver_tail(head):
        nonlocal checked
        checked += 1
        tag = actor.driver[2*actor.index[head]][3]
        assert tag[0] == 'arc'
        tail, actual_head = actor.arcs[tag[1]]
        assert actor.names[actual_head] == head
        return actor.names[tail]

    assert driver_tail(4) == 3
    for i, h in enumerate(hubs):
        assert driver_tail(h) == (4 if i == k else hubs[i+1])
    for f in fan:
        assert driver_tail(f) == hubs[-1]
    for j, token in enumerate(word):
        with NoOracle(traps):
            actor.delete(token)
        assert driver_tail(4) == hubs[j]
        for i, h in enumerate(hubs):
            expected = (q if i == 0 else hubs[i-1]) if i <= j else (
                4 if i == k else hubs[i+1])
            assert driver_tail(h) == expected, (j, i, driver_tail(h), expected)
        for f in fan:
            assert driver_tail(f) == (hubs[-1] if j == 0 else hubs[0])
    assert traps['live_oracle_calls'] == 0
    return checked


def chain_guard(k, heads):
    names, arcs, word, fan, hubs = reverse_chain(k, heads)
    row, _, head_hist, actor = audit(
        names, arcs, word, flat=True, fixed_tree=True, details=True)
    token = arcs.index((4, hubs[-1]))
    group = actor.owner[token]
    deleted_head = actor.index[4]
    events = [e for e in row['events'] if e['group'] == group]
    # Same tested group, same genuine head, same old selected tail.
    assert head_hist[group, deleted_head] == k+1
    assert [e['step'] for e in events] == list(range(k+1))
    assert all(e['causal_head'] == e['selected_tail'] == 4 for e in events)
    assert row['max_head'] == row['max_selected'] == k+1
    expected = 3*(k+1)*(k+2)//2 + heads*(k+4)
    assert row['U'] == expected
    assert row['U'] <= len(names)*len(arcs)
    fields = check_chain_certificate_trace(names, arcs, word, fan, hubs)
    # Keep details only for the minimal reproducible guard.
    if (k, heads) != (2, 1):
        row.pop('events')
    return dict(kind='reverse_chain', k=k, fan_count=heads,
                names=names if (k, heads) == (2, 1) else None,
                arcs=arcs if (k, heads) == (2, 1) else None,
                word=word if (k, heads) == (2, 1) else None,
                fixed_tested_arc=(4, hubs[-1]),
                exact_head_and_selected_tail_multiplicity=k+1,
                exact_U=expected, induction_driver_checks=fields, **row)


def strong_certificate_guard():
    """A D-preserver need not be a strong certificate under insertions.

    This blocks automatic transfer of an ordinary sparsification tree;
    it says nothing against context-aware sparsification.
    """
    names = (0, 1, 2, 3)
    certificate = [(0, 1), (1, 2), (1, 3)]
    graph = certificate + [(2, 3)]
    added = [(0, 2)]
    work = Work()
    c, _, _ = exact_dominators(names, certificate, 0, work)
    g, _, _ = exact_dominators(names, graph, 0, work)
    ca, _, _ = exact_dominators(names, certificate+added, 0, work)
    ga, _, _ = exact_dominators(names, graph+added, 0, work)
    assert c == g
    assert ca[3] == 1 and ga[3] == 0
    return dict(kind='not_a_strong_certificate', names=names, graph=graph,
                certificate=certificate, inserted=added,
                original_D=g, certificate_plus_D=ca, graph_plus_D=ga,
                reference_work=vars(work), checker_only=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes', default='2,3,4,6,8,12,16')
    parser.add_argument('--output', type=Path,
                        default=HERE/'dom_closure_decision_results.json')
    args = parser.parse_args()
    sizes = tuple(map(int, args.sizes.split(',')))
    rows = [chain_guard(k, h) for k in sizes for h in (1, k, 2*k+1)]
    tails = [shadow_law(k) for k in sizes]
    files = ('dom_closure_decision.py', 'dom_causal_incidence_audit.py',
             'dom_head_target_packet.py', 'dom_stable_certificate_packet.py',
             'dom_sparse_support_packet.py', 'dom_retained_offer.py',
             'dom_retained_packet.py', 'dom_live_group_packet.py',
             'dom_support_mass_packet.py', 'dom_overlap_wave.py')
    result = dict(rows=rows, tail_guards=tails,
                  strong_certificate_guard=strong_certificate_guard(),
                  scope='Focused legal-policy refutations; not a general time theorem',
                  producer_changed=False, post_answer_only=True,
                  causal_tail_constant_cap_refuted=True,
                  causal_head_constant_cap_refuted=True,
                  selected_tail_constant_cap_refuted=True,
                  per_group_O_n_bound_proved=False,
                  general_bound_closed=False,
                  source_sha256={name: hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                                 for name in files})
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', legal_chain_words=len(rows),
                          chain_deletions=sum(r['deletions'] for r in rows),
                          tail_guards=len(tails),
                          general_bound_closed=False, output=str(args.output))))


if __name__ == '__main__':
    main()
