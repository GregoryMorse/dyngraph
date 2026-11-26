"""Derive whole-workload timings and drift diagnostics from the frozen raw runs.

No timings are rerun or altered. Full-sequence speedups are ratios of sums,
one per seed, then medians / bootstrap CIs across seeds. Drift uses independent
reachability searches on exactly the deterministic benchmark update sequence.
Use --check to verify the JSON and both generated manuscript tables bytewise.
"""
import argparse
import gzip
import hashlib
import json
from math import fsum
from pathlib import Path
import statistics
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import bench_paper as bench


def reach_size(succ):
    seen, todo = {1}, [1]
    for u in todo:
        for v in succ[u]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    return len(seen)


def summary(vals):
    return dict(median=statistics.median(vals), ci95=bench.boot_ci(vals),
                minimum=min(vals), maximum=max(vals))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--tables-only', action='store_true',
                      help='verify the frozen JSON and write only the two table bodies')
    args = ap.parse_args()
    data = json.loads((ROOT/'bfs/paper_data5.json').read_text())
    raw_hashes, families = {}, {}

    def read(name):
        p = ROOT/'bfs/raw'/name
        raw_hashes[name] = hashlib.sha256(p.read_bytes()).hexdigest()
        with gzip.open(p, 'rt') as f:
            return json.load(f)

    for key in data['families']:
        fam, nstr = key.rsplit('-n', 1)
        n = int(nstr)
        runs = []
        for seed in data['meta']['seeds']:
            dyn, reb, order = [read(f'{key}-s{seed:02d}-{m}.json.gz')
                               for m in ('dyn', 'reb', 'order')]
            succ, ops = bench.config_ops(fam, n, seed, 400)
            assert len(ops) == 400 == len(dyn['dyn_us'])
            assert dyn['kind'] == [k for k, _, _ in ops]
            original = {(x, y) for x in succ for y in succ[x]}
            never_deleted = set(original)
            r0 = reach_size(succ)
            reaches, expected_reach = [], r0
            for i, (kind, x, y) in enumerate(ops):
                if kind == 'add':
                    assert y not in succ[x]
                    succ[x].add(y)
                else:
                    assert y in succ[x]
                    succ[x].remove(y)
                    never_deleted.discard((x, y))
                reached = reach_size(succ)
                expected_reach += dyn['reach_delta'][i]
                assert expected_reach == reached, (key, seed, i)
                reaches.append(reached)
            end_arcs = {(x, y) for x in succ for y in succ[x]}
            assert len(end_arcs) == dyn['m_end']
            assert len(original) == dyn['m0']
            # Use the same summation method on every supported Python version.
            dynamic_core = fsum(dyn['dyn_us'])
            rebuild_core = fsum(reb['reb_us'])
            row = dict(seed=seed,
                core_total_speedup=rebuild_core / dynamic_core,
                reclamation_total_speedup=fsum(reb['reb_us_e2e']) / fsum(dyn['dyn_us_e2e']),
                order_total_speedup=fsum(order['ord_us']) / dynamic_core,
                dynamic_core_total_us=dynamic_core,
                rebuild_core_total_us=rebuild_core,
                original_arcs_present_end=len(original & end_arcs)/len(original),
                original_arcs_never_deleted=len(never_deleted)/len(original),
                reach_initial=r0, reach_end=reaches[-1],
                reach_median=statistics.median(reaches),
                reach_min=min(reaches), reach_max=max(reaches),
                reach_quartile_medians=[statistics.median(reaches[i:i+100])
                                        for i in range(0, 400, 100)])
            selected = [i for i in range(400)
                        if not dyn['inert'][i] and dyn['kind'][i] == 'del']
            zero = [i for i in selected if dyn['P'][i] == 0]
            row['noninert_deletions'] = len(selected)
            row['zero_position_deletions'] = len(zero)
            row['zero_position_fraction'] = len(zero)/len(selected) if selected else None
            for field, name in [('W', 'work'), ('E', 'events'), ('dyn_us', 'core_us'),
                                ('pops', 'pops')]:
                row['zero_position_' + name] = statistics.median(
                    [dyn[field][i] for i in zero]) if zero else None
            runs.append(row)
        scalar_keys = [k for k in runs[0] if k not in ('seed', 'reach_quartile_medians')]
        aggregate = {k: summary([r[k] for r in runs if r[k] is not None])
                     for k in scalar_keys if any(r[k] is not None for r in runs)}
        families[key] = dict(per_run=runs, aggregate=aggregate)
        print(key, {k: aggregate[k]['median'] for k in
            ('core_total_speedup', 'reclamation_total_speedup', 'reach_median',
             'original_arcs_present_end')}, flush=True)

    result = dict(protocol='ratios of 400-operation timing sums; median across 10 seeds; '
                  '2000-resample percentile bootstrap of the median, seed 0. '
                  'Graph mutation excluded. Reach sizes measured after each update. '
                  'Initial arcs present at end may have been deleted then reinserted; '
                  'never-deleted fraction reported separately in JSON.',
                  raw_sha256=raw_hashes, families=families)

    def formatted(a, key):
        v = a[key]
        return f"{v['median']:.2f} [{v['ci95'][0]:.2f},\\,{v['ci95'][1]:.2f}]"

    timing = [r'\begin{tabular}{llll}', r'\toprule',
              r'family & full core sp & full reclamation sp & full order sp\\', r'\midrule']
    drift = [r'\begin{tabular}{lrrrr}', r'\toprule',
             r'family & initial arcs at end (\%) & never deleted (\%) & median $|R|$ & final $|R|$\\',
             r'\midrule']
    for key, disp in bench.TABLE_ROWS:
        a = families[key]['aggregate']
        timing.append(disp + ' & ' + ' & '.join(formatted(a, k) for k in
            ('core_total_speedup', 'reclamation_total_speedup', 'order_total_speedup')) + r'\\')
        drift.append(disp + ' & ' + ' & '.join([
            f"{100*a['original_arcs_present_end']['median']:.1f}",
            f"{100*a['original_arcs_never_deleted']['median']:.1f}",
            f"{a['reach_median']['median']:g}", f"{a['reach_end']['median']:g}"]) + r'\\')
    timing += [r'\bottomrule', r'\end{tabular}']
    drift += [r'\bottomrule', r'\end{tabular}']
    files = {'bfs/workload_analysis.json': json.dumps(result, indent=2) + '\n',
             'bfs_paper/tab_workload_rows.tex': '\n'.join(timing) + '\n',
             'bfs_paper/tab_drift_rows.tex': '\n'.join(drift) + '\n'}
    for name, content in files.items():
        encoded = content.encode('utf-8')
        if args.check or (args.tables_only and name == 'bfs/workload_analysis.json'):
            assert (ROOT/name).read_bytes() == encoded, name
        else:
            (ROOT/name).write_bytes(encoded)
    print('PASS: workload statistics, independently reconstructed reachability, and drift tables.', flush=True)


if __name__ == '__main__':
    main()
