"""Recompute paper summaries/tables from raw data, without rerunning timings."""
from pathlib import Path
import gzip
import hashlib
import json
import subprocess
import sys
import tempfile
import bench_paper as bench

ROOT = Path(__file__).resolve().parents[1]


def main():
    data = json.loads((ROOT/'bfs/paper_data5.json').read_text())
    recorded = data['meta']['source_sha256']
    required = {'graph.py', 'bfs/adjacency.py', 'bfs/bfs_tree.py', 'bfs/lex_cert.py',
                'bfs/bfs_inc.py', 'bfs/bfs_dec.py', 'bfs/bfs_lex.py', 'bfs/bench_paper.py'}
    assert required <= set(recorded), 'Timing source manifest is incomplete; regenerate the campaign.'
    for name, digest in recorded.items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest, (
            name, 'timings belong to another source version; regenerate the campaign')
    count = 0
    def read(name):
        nonlocal count
        count += 1
        with gzip.open(ROOT/'bfs/raw'/name, 'rt') as f:
            return json.load(f)
    generated = {}
    for key, entry in data['families'].items():
        runs = [bench.summarize_run(*(read(f'{key}-s{s:02d}-{mode}.json.gz')
                  for mode in ('dyn', 'reb', 'order'))) for s in data['meta']['seeds']]
        assert runs == entry['per_run'], (key, 'run summaries differ')
        agg = bench.aggregate_runs(runs)
        for mode, target in [('dynmem', 'mem_rss_dyn'), ('rebmem', 'mem_rss_reb')]:
            vals = [read(f'{key}-s{s:02d}-{mode}.json.gz')['peak_rss']
                    for s in data['meta']['seeds'][:3]]
            agg[target] = dict(median=bench.pct(vals,.5), min=min(vals), max=max(vals))
        assert agg == entry['aggregate'], (key, 'aggregates differ')
        generated[key] = dict(aggregate=agg, per_run=runs)
        print(key, 'verified', flush=True)
    with tempfile.TemporaryDirectory() as folder:
        bench.emit_tables(generated, folder)
        for p in Path(folder).glob('*.tex'):
            # TeX content must match; the emitter uses the host's line endings.
            expected_table = p.read_bytes().replace(b'\r\n', b'\n')
            actual_table = (ROOT/'bfs_paper'/p.name).read_bytes().replace(b'\r\n', b'\n')
            assert expected_table == actual_table, p.name
    adv = read('adversarial.json.gz')
    rows = adv['recs']
    if 'runs' in adv:
        runs = [read(f"path-n{adv['n']}-s{s:02d}-adv.json.gz") for s in adv['repeats']]
        assert runs == adv['runs'], 'adversarial process records differ'
        assert rows == [dict(row, repeat=run['repeat']) for run in runs for row in run['recs']]
        per_run = [bench.pct([r['dyn_us'] for r in run['recs']],.5) for run in runs]
        summary = dict(n=adv['n'], rounds=adv['rounds'], rounds_per_repeat=adv['rounds_per_repeat'],
            repeats=adv['repeats'], P_p50=bench.pct([r['P'] for r in rows],.5),
            P_min=min(r['P'] for r in rows), dyn_us_p50=round(bench.pct(per_run,.5),1),
            dyn_us_per_run_medians=per_run,
            repetition_note='Ten fresh-process repeats of a deterministic workload; repeat IDs are not random graph seeds.')
    else:
        summary = dict(n=adv['n'], rounds=adv['rounds'],
            P_p50=bench.pct([r['P'] for r in rows],.5), P_min=min(r['P'] for r in rows),
            dyn_us_p50=round(bench.pct([r['dyn_us'] for r in rows],.5),1))
    assert summary == data['adversarial'], 'adversarial summary differs'
    expected = len(data['families'])*(3*len(data['meta']['seeds'])+2*len(data['meta']['seeds'][:3]))+1+len(adv.get('runs',[]))
    assert count == expected, (count, expected)
    subprocess.run([sys.executable, str(ROOT/'bfs/analyze_workloads.py'), '--check'], check=True)
    print(f"PASS: {count} raw files, {len(data['families'])*len(data['meta']['seeds'])} runs, "
          f"{len(data['families'])} configurations, all five generated tables and adversarial summary.")


if __name__ == '__main__':
    main()
