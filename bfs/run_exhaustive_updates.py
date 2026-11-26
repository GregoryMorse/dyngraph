"""Run all labelled loopless n=5 singles and n=4 ordered pairs, resumably."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, required=True)
    ap.add_argument('--workers', type=int, default=4)
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name('test_exhaustive_updates.py')
    jobs = [(5, 1, i * 65536, (i + 1) * 65536) for i in range(16)]
    jobs.insert(0, (4, 2, 0, 4096))

    def run(job):
        n, depth, start, stop = job
        cp = args.output / f'n{n}-d{depth}-{start:07d}-{stop:07d}.json'
        cmd = [sys.executable, str(source), '--n', str(n), '--depth', str(depth),
               '--start', str(start), '--stop', str(stop), '--checkpoint', str(cp)]
        if cp.exists():
            cmd.append('--resume')
        with cp.with_suffix('.log').open('a', encoding='utf-8') as log:
            result = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT,
                creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0))
        assert result.returncode == 0, (job, result.returncode, cp)
        data = json.loads(cp.read_text())
        assert data['status'] == 'complete'
        print(f'PASS {job}: {data["counts"]}', flush=True)
        return cp, data

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        results = list(pool.map(run, jobs))
    totals = {k: 0 for k in ('single_graphs', 'single_updates', 'pair_graphs',
                             'ordered_pairs', 'validated_states')}
    source_hashes = results[0][1]['spec']['source_sha256']
    for cp, d in results:
        assert d['spec']['source_sha256'] == source_hashes
        c = d['counts']
        if d['spec']['depth'] == 1:
            totals['single_graphs'] += c['graphs']
            totals['single_updates'] += c['add'] + c['del']
        else:
            totals['pair_graphs'] += c['graphs']
            totals['ordered_pairs'] += c['pairs']
        totals['validated_states'] += c['validated_states']
    assert totals == dict(single_graphs=1048576, single_updates=20971520,
                         pair_graphs=4096, ordered_pairs=589824,
                         validated_states=22151168), totals
    summary = dict(status='complete', totals=totals, source_sha256=source_hashes,
        shards={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p, _ in results},
        coverage='All labelled loopless graphs, fixed root 1; ordinary static '
                 'initial order; no isomorphism reduction. Every intermediate '
                 'state validated. Not all valid initial orders or vertex types.')
    (args.output/'SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == '__main__':
    main()
