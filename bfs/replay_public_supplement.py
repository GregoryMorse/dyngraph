"""Check the extracted LexBFS supplement, run regressions and replay the tables."""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXHAUSTIVE = ROOT / 'bfs/verification/exhaustive_214'
FRINGE = ROOT / 'bfs/verification/fringe_214'
EXHAUSTIVE_SHARDS = ((4, 2, 0, 4096), *(
    (5, 1, start, start + 65536) for start in range(0, 1 << 20, 65536)
))
IMPLEMENTATION = {'graph.py', 'bfs/adjacency.py', 'bfs/bfs_tree.py',
                  'bfs/lex_cert.py', 'bfs/bfs_lex.py', 'bfs/bfs_inc.py', 'bfs/bfs_dec.py'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify_source_hashes(hashes):
    for name, digest in hashes.items():
        assert sha((ROOT / name).read_bytes()) == digest, name


def check_exhaustive_evidence():
    summary = json.loads((EXHAUSTIVE / 'SUMMARY.json').read_bytes())
    assert summary['status'] == 'complete'
    assert set(summary['source_sha256']) == IMPLEMENTATION | {'bfs/test_exhaustive_updates.py'}
    verify_source_hashes(summary['source_sha256'])
    totals = Counter()
    indices = set()
    for n, depth, start, stop in EXHAUSTIVE_SHARDS:
        name = f'n{n}-d{depth}-{start:07d}-{stop:07d}.json'
        indices.add(name)
        raw = (EXHAUSTIVE / name).read_bytes()
        assert sha(raw) == summary['shards'][name], name
        shard = json.loads(raw)
        spec, counts = shard['spec'], shard['counts']
        assert (spec['n'], spec['depth'], spec['start'], spec['stop']) == (n, depth, start, stop)
        assert spec['root'] == 1 and not spec['loops']
        assert spec['initial_order'] == 'static builder; integer vertices 1..n'
        assert spec['source_sha256'] == summary['source_sha256']
        assert shard['status'] == 'complete' and shard['next_mask'] == stop
        assert counts['graphs'] == stop - start
        edits = (stop - start) * (n * (n - 1)) ** depth
        assert counts['validated_states'] == edits * depth
        if depth == 1:
            assert counts['add'] + counts['del'] == edits
            totals.update(single_graphs=counts['graphs'], single_updates=edits)
        else:
            assert counts['pairs'] == edits
            assert sum(counts[key] for key in ('add_add', 'add_del', 'del_add', 'del_del')) == edits
            totals.update(pair_graphs=counts['graphs'], ordered_pairs=edits)
        totals.update(validated_states=counts['validated_states'])
    assert indices == set(summary['shards'])
    assert dict(totals) == summary['totals']
    print(f"PASS: all 17 completed exhaustive checkpoints, {totals['validated_states']:,} state validations.",
          flush=True)


def run_regressions():
    env = {**os.environ, 'PYTHONPATH': str(ROOT)}
    command = [sys.executable, '-B']
    for name in ('test_adjacency.py', 'test_bfs_tree.py', 'test_nolex_insertion.py'):
        subprocess.run([*command, str(ROOT / 'bfs' / name)], cwd=ROOT, env=env, check=True)
    boundary = json.loads((EXHAUSTIVE / 'boundary.json').read_bytes())
    assert boundary['status'] == 'complete'
    assert (boundary['counts']['updates'], boundary['counts']['boundary_checks']) == (94184, 45156)
    assert set(boundary['source_sha256']) == IMPLEMENTATION | {'bfs/test_boundary_model.py'}
    verify_source_hashes(boundary['source_sha256'])
    with tempfile.TemporaryDirectory(prefix='bfs-boundary-') as folder:
        report = Path(folder) / 'boundary.json'
        subprocess.run([*command, str(ROOT / 'bfs/test_boundary_model.py'), str(report)],
                       cwd=ROOT, env=env, check=True)
        actual = json.loads(report.read_bytes())
    assert actual == boundary
    print('PASS: fresh regressions and 45,156 boundary comparisons in 94,184 updates.', flush=True)


def check_fringe_evidence():
    summary = json.loads((FRINGE / 'SUMMARY.json').read_bytes())
    assert set(summary['source_sha256']) == IMPLEMENTATION | {'bfs/bench_paper.py', 'bfs/check_fringe_scale.py'}
    verify_source_hashes(summary['source_sha256'])
    subprocess.run([sys.executable, '-B', str(ROOT / 'bfs/analyze_fringe_scale.py'),
                    str(FRINGE), '--check'], cwd=ROOT, check=True)


def main():
    if not __debug__:
        raise RuntimeError('supplement validation requires Python assertions')
    manifest = json.loads((ROOT/'SUPPLEMENT_MANIFEST.json').read_text(encoding='utf-8'))
    assert manifest['format'] == 1 and manifest['raw_file_count'] == 443
    verify_source_hashes(manifest['files_sha256'])
    assert len(manifest['files_sha256']) == 443 + manifest['source_files_total']
    check_exhaustive_evidence()
    run_regressions()
    check_fringe_evidence()
    paper = ROOT/'bfs_paper'
    paper.mkdir(exist_ok=True)
    sys.path.insert(0, str(ROOT/'bfs'))
    import bench_paper
    data = json.loads((ROOT/'bfs/paper_data5.json').read_text(encoding='utf-8'))
    bench_paper.emit_tables(data['families'], paper)
    subprocess.run([sys.executable, '-B', str(ROOT/'bfs/analyze_workloads.py'), '--tables-only'],
                   cwd=ROOT, check=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'bfs/verify_paper_data.py')],
                   cwd=ROOT, check=True)
    for name, digest in manifest['table_sha256_lf'].items():
        assert sha((paper/name).read_bytes().replace(b'\r\n', b'\n')) == digest, name
    for name, digest in manifest['files_sha256'].items():
        assert sha((ROOT/name).read_bytes()) == digest, ('replay changed source record', name)
    print('PASS: packaged source/data hashes, 443 raw records, and all five table hashes.')


if __name__ == '__main__':
    main()
