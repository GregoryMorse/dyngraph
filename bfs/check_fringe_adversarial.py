"""Untimed original-Python fringe counts on explicitly relabelled paths.

fam_path ignores its seed. This experiment instead fixes root 1 and
permutes labels 2..n, then toggles the same structural shortcut. These are
isomorphic representations of one graph family, not independent graph
samples. The identity case must reproduce the existing trace exactly.
This harness invokes original Python only. It collects no timings and
leaves production sources and existing records unchanged.
"""
from collections import Counter
from pathlib import Path
import argparse
import csv
import gc
import gzip
import hashlib
import inspect
import json
import random
import statistics
import sys

from check_fringe_scale import ROOT, SITES, node_audit, bench, bfs_inc, bfs_dec, lex_cert


class FringeTrace:
    def __init__(self):
        self.original = lex_cert.fringe_at
        lines, start = inspect.getsourcelines(self.original)
        self.locations = {}
        for name, code in SITES.items():
            found = [start+i for i, line in enumerate(lines) if line.strip() == code]
            assert len(found) == 1, (name, found)
            self.locations[found[0]] = name
        self.rows = []
        self.context = {}
        self.counts = Counter()

    def local_trace(self, frame, event, arg):
        if event == 'line':
            key = self.locations.get(frame.f_lineno)
            if key:
                self.counts[key] += 1
        return self.local_trace

    def trace(self, frame, event, arg):
        if (event == 'call' and frame.f_code.co_filename == self.original.__code__.co_filename
                and frame.f_code.co_name in ('fringe_at', 'live_cell', 'add')):
            return self.local_trace
        return None

    def measured(self, cert, bi, br, T):
        assert sys.gettrace() is None
        e, nodes = node_audit(cert, T)
        s = len(br) - T + len(cert.residue)
        prior = lex_cert.RESUME_STATS.get('fringe_nodes', 0)
        self.counts = Counter()
        sys.settrace(self.trace)
        try:
            result = self.original(cert, bi, br, T)
        finally:
            sys.settrace(None)
        c = self.counts
        visits = lex_cert.RESUME_STATS.get('fringe_nodes', 0) - prior
        assert c['leaf_lookup'] == c['group_lookup'] == s
        assert c['parent_read'] == c['path_append'] == c['memo_write']
        assert c['memo_contains'] == c['parent_read'] + c['memo_read']
        assert c['time_test'] == visits == s + c['parent_read']
        assert c['new_group_append'] == c['group_write'] == len(result[0])
        assert c['new_group_append'] + c['member_append'] == s
        assert sum(len(group) for _, group in result[0]) == s
        assert visits <= s + 2*e and c['memo_read'] <= s
        primitives = sum(c.values()) + c['group_write'] + 2*c['member_append']
        assert primitives <= 12*s + 10*e and 16*s + 8*e > 0
        self.rows.append(dict(self.context, T=T, s=s, e=e, certificate_nodes=nodes,
            groups=len(result[0]), visits=visits, visit_bound=s+2*e,
            primitives=primitives, primitive_bound=12*s+10*e,
            ratio=primitives/max(1, s+e), normalized_ratio=primitives/(16*s+8*e),
            new_container_allocations=2*c['new_group_append']+s+3,
            **{k: c[k] for k in SITES}))
        return result


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--n', type=int, default=2000)
    ap.add_argument('--seeds', type=int, default=10)
    ap.add_argument('--rounds', type=int, default=40)
    ap.add_argument('--baseline', type=Path, default=ROOT/'bfs/verification/fringe_scale',
        help='Directory containing a completed, source-matching fringe-scale audit.')
    args = ap.parse_args()
    assert args.n >= 5 and args.seeds > 0 and args.rounds > 0
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    source_names = ['graph.py', 'bfs/adjacency.py', 'bfs/bfs_tree.py', 'bfs/lex_cert.py', 'bfs/bfs_inc.py',
        'bfs/bfs_dec.py', 'bfs/bfs_lex.py', 'bfs/bench_paper.py',
        'bfs/check_fringe_scale.py', 'bfs/check_fringe_adversarial.py']
    before = {p: sha(ROOT/p) for p in source_names}
    baseline_dir = args.baseline.resolve()
    old_summary = json.loads((baseline_dir/'SUMMARY.json').read_text(encoding='utf-8'))
    assert old_summary['status'] == 'complete', 'Require a completed baseline audit.'
    for p, digest in old_summary['source_sha256'].items():
        assert before[p] == digest, p
    baseline_path = baseline_dir/f'adversarial-path-n{args.n}.json.gz'
    baseline = json.loads(gzip.decompress(baseline_path.read_bytes()))
    first_repeat = baseline[0]['seed']
    baseline = [r for r in baseline if r['seed'] == first_repeat and r['update'] < args.rounds]
    assert args.n == baseline[0]['n'] and args.rounds == len(baseline), 'Match the published baseline protocol.'
    trace = FringeTrace()
    old_inc, old_dec = bfs_inc.fringe_at, bfs_dec.fringe_at
    bfs_inc.fringe_at = bfs_dec.fringe_at = trace.measured
    variants, summaries = [], []
    try:
        for seed in [None] + list(range(args.seeds)):
            label = 'identity' if seed is None else f'relabel-seed-{seed}'
            tail = list(range(2, args.n+1))
            if seed is not None:
                random.Random(seed).shuffle(tail)
            path = [1] + tail
            assert len(set(path)) == args.n and path[0] == 1
            variants.append(dict(variant=label, seed=seed, path=path))
            succ0 = {v: set() for v in range(1, args.n+1)}
            for v, w in zip(path, path[1:]):
                succ0[v].add(w)
            succ, pred, tree, bi, br, bl, cert = bench._fresh(succ0)
            at = len(trace.rows)
            for i in range(args.rounds):
                kind = 'add' if i % 2 == 0 else 'del'
                x, y = path[1], path[-1]
                old_positions = dict(bi)
                trace.context = dict(variant=label, n=args.n, seed=seed,
                    update=i, kind=kind, x=x, y=y)
                prior_rows = len(trace.rows)
                bench.mutate(kind, x, y, succ, pred)
                lex_cert.RESUME_STATS = {}
                bench.maintain(kind, x, y, succ, pred, tree, bi, br, bl, cert)
                lex_cert.RESUME_STATS = None
                assert len(trace.rows) == prior_rows + 1
                P = sum(old_positions[v] != bi.get(v) for v in old_positions)
                assert P in (args.n-3, args.n-2)
                trace.rows[-1]['moved_positions'] = P
                bench._validate_state(succ, pred, tree, bi, br, bl, cert, f'{label} op {i}')
                if seed is None:
                    # A separately implemented tracer must reproduce every
                    # pre-existing measured field on the identity input.
                    for k, value in baseline[i].items():
                        if k not in ('config', 'seed'):
                            assert trace.rows[-1][k] == value, (i, k, trace.rows[-1][k], value)
                gc.collect()
            selected = trace.rows[at:]
            ratios = [r['normalized_ratio'] for r in selected]
            entry = dict(variant=label, seed=seed, calls=len(selected),
                minimum=min(ratios), median=statistics.median(ratios), maximum=max(ratios),
                min_moved_positions=min(r['moved_positions'] for r in selected),
                max_moved_positions=max(r['moved_positions'] for r in selected))
            summaries.append(entry)
            print(json.dumps(entry), flush=True)
            del succ, pred, tree, bi, br, bl, cert
            gc.collect()
    finally:
        bfs_inc.fringe_at, bfs_dec.fringe_at = old_inc, old_dec
        lex_cert.RESUME_STATS = None
        sys.settrace(None)
    assert before == {p: sha(ROOT/p) for p in source_names}
    assert len({tuple(v['path']) for v in variants}) == len(variants)
    profile_fields = list(SITES) + ['T', 's', 'e', 'certificate_nodes', 'groups',
        'visits', 'primitives', 'new_container_allocations', 'moved_positions']
    profiles_match = all(all(r[k] == trace.rows[r['update']][k] for k in profile_fields)
                         for r in trace.rows[args.rounds:])
    raw_path = out/'COUNTS.json.gz'
    raw_path.write_bytes(gzip.compress(json.dumps(trace.rows).encode('utf-8'), mtime=0))
    variants_path = out/'LABELINGS.json'
    variants_path.write_text(json.dumps(variants, indent=2)+'\n', encoding='utf-8')
    with (out/'RATIOS.csv').open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=list(summaries[0]))
        writer.writeheader()
        writer.writerows(summaries)
    result = dict(status='complete', n=args.n, rounds=args.rounds, relabelings=args.seeds,
        identity_calls=args.rounds, baseline_repeat=first_repeat, new_relabelled_calls=args.seeds*args.rounds,
        total_calls=len(trace.rows), all_states_validated=True,
        identity_reproduces_all_baseline_counters=True,
        all_relabelled_counter_vectors_match_identity=profiles_match,
        all_visit_bounds_passed=True, all_primitive_bounds_passed=True,
        source_sha256=before, counter_sites=SITES, python=sys.version,
        baseline_sha256={str(baseline_path.relative_to(ROOT).as_posix()): sha(baseline_path),
            str((baseline_dir/'SUMMARY.json').relative_to(ROOT).as_posix()): sha(baseline_dir/'SUMMARY.json')},
        data_sha256={p.name: sha(p) for p in [raw_path, variants_path, out/'RATIOS.csv']},
        protocol='Root 1 fixed; Python Random(seed) shuffles labels 2..n. Vertex dictionary is in numerical order. The structural shortcut from the second to the last path vertex alternates add/delete. Each run starts fresh.',
        interpretation=f'Selected Python primitives only; allocations are separately reported and excluded. No latency measurement or asymptotic proof. Relabelings are isomorphic representations of one deterministic graph family, not independent graph samples. The {args.rounds} identity calls repeat a baseline process repetition; only the relabelled calls are additional.',
        configurations=summaries)
    (out/'SUMMARY.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    lines = ['# Relabelled adversarial path: untimed fringe counters', '',
        f'n = {args.n}; {args.rounds} shortcut toggles per representation.', '',
        result['interpretation'], '', result['protocol'], '',
        'The denominator is the separate Lean normalized charge 16s+8e; its',
        'units differ from the selected Python numerator. Ratios do not measure',
        'tightness of the Lean coefficients for Python.', '',
        '| Representation | Calls | Min | Median | Max |',
        '|---|---:|---:|---:|---:|']
    lines += [f"| {r['variant']} | {r['calls']} | {r['minimum']:.6f} | {r['median']:.6f} | {r['maximum']:.6f} |" for r in summaries]
    lines += ['', 'Every update passed the existing full state validator and moved n-3 or',
        'n-2 positions. Every call satisfied visits <= s+2e and the selected',
        'Python primitive envelope <= 12s+10e. The identity run reproduced all',
        'previously recorded counter fields. Complete path labelings and per-call',
        'records accompany this table. This untimed audit changes neither the',
        f"current {old_summary['fringe_calls']:,}-call fringe campaign nor the timing records.", '']
    if profiles_match:
        lines += ['All tested relabelings produced the same counter vector at each update',
            'as the identity run. This supports label robustness on this family; it',
            'adds no new structural workload or independent latency evidence.', '']
    (out/'RATIOS.md').write_text('\n'.join(lines), encoding='utf-8')
    print(json.dumps({k: result[k] for k in ('status', 'total_calls', 'new_relabelled_calls')}), flush=True)


if __name__ == '__main__':
    main()
