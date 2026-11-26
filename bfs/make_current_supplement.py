"""Build a source-bound, paper-free LexBFS code and benchmark review ZIP.

The 4.35.0-rc3 Lean proofs have separate source-only Palomar packages. This
archive contains the Python prototype, test sources and empirical evidence.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile

from replay_public_supplement import (
    EXHAUSTIVE, EXHAUSTIVE_SHARDS, FRINGE, check_exhaustive_evidence, check_fringe_evidence,
)


ROOT = Path(__file__).resolve().parents[1]
FILES = [
    'LICENSE', 'graph.py',
    'bfs/adjacency.py', 'bfs/bfs_tree.py', 'bfs/lex_cert.py',
    'bfs/bfs_inc.py', 'bfs/bfs_dec.py', 'bfs/bfs_lex.py',
    'bfs/bench_paper.py', 'bfs/run_bench.py', 'bfs/analyze_workloads.py',
    'bfs/verify_paper_data.py', 'bfs/test_bfs_tree.py',
    'bfs/test_nolex_insertion.py', 'bfs/test_adjacency.py',
    'bfs/test_boundary_model.py', 'bfs/test_exhaustive_updates.py',
    'bfs/run_exhaustive_updates.py', 'bfs/SPEC.md',
    'bfs/check_fringe_scale.py', 'bfs/analyze_fringe_scale.py', 'bfs/plot_fringe_scale.py',
    'bfs/README_CURRENT_SUPPLEMENT.md', 'bfs/replay_public_supplement.py',
    'bfs/make_current_supplement.py', 'bfs/paper_data5.json',
    'bfs/workload_analysis.json', 'bfs/bench_checkpoint.json',
    'bfs/verification/paper_benchmark_reproduction_170.json',
    'bfs/verification/paper_source_bundle_check_20261125.json',
    'bfs/verification/exhaustive_214_run.json',
]
FILES += [(EXHAUSTIVE / filename).relative_to(ROOT).as_posix()
          for filename in ('SUMMARY.json', 'boundary.json', *(
              f'n{n}-d{depth}-{start:07d}-{stop:07d}.json'
              for n, depth, start, stop in EXHAUSTIVE_SHARDS
          ))]
FILES += [(FRINGE / filename).relative_to(ROOT).as_posix()
          for filename in ('SUMMARY.json', 'COUNTS.csv.gz', 'RATIOS.json', 'fringe_scale.svg')]
TABLES = [
    'tab_classes_rows.tex', 'tab_headroom_rows.tex', 'tab_order_rows.tex',
    'tab_workload_rows.tex', 'tab_drift_rows.tex',
]
PRIVATE_SUFFIXES = {'.tex', '.bib', '.bbl', '.pdf', '.doc', '.docx', '.odt'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.run(['git', *args], cwd=ROOT, check=True,
                          capture_output=True).stdout


def matches_head(path, content):
    result = subprocess.run(['git', 'show', f'HEAD:{path}'], cwd=ROOT,
                            capture_output=True)
    return result.returncode == 0 and result.stdout == content


def expected_raw(data):
    families, seeds = data['families'], data['meta']['seeds']
    names = {f'bfs/raw/{key}-s{seed:02d}-{mode}.json.gz'
             for key in families for seed in seeds
             for mode in ('dyn', 'reb', 'order')}
    names |= {f'bfs/raw/{key}-s{seed:02d}-{mode}.json.gz'
              for key in families for seed in seeds[:3]
              for mode in ('dynmem', 'rebmem')}
    names.add('bfs/raw/adversarial.json.gz')
    names |= {f"bfs/raw/path-n{data['adversarial']['n']}-s{seed:02d}-adv.json.gz"
              for seed in data['adversarial']['repeats']}
    return names


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', default='artifacts/dynlexbfs_code_candidate.zip')
    parser.add_argument('--allow-uncommitted', action='store_true')
    args = parser.parse_args()

    # This replays all 443 records and all five private table inputs, without
    # retiming. It also checks that the recorded timing sources are current.
    subprocess.run([sys.executable, '-B', str(ROOT/'bfs/verify_paper_data.py')],
                   cwd=ROOT, check=True)
    check_exhaustive_evidence()
    check_fringe_evidence()
    data = json.loads((ROOT/'bfs/paper_data5.json').read_text(encoding='utf-8'))
    found_raw = {p.relative_to(ROOT).as_posix()
                 for p in (ROOT/'bfs/raw').glob('*.json.gz')}
    raw = expected_raw(data)
    if found_raw != raw or len(raw) != 443:
        raise RuntimeError('Raw inventory differs from the 443-record campaign: '
                           f'missing={sorted(raw-found_raw)}, extra={sorted(found_raw-raw)}')

    if len(set(FILES)) != len(FILES):
        raise RuntimeError('Duplicate source member')
    paths = sorted(set(FILES) | raw)
    if any(p.startswith('bfs_paper/') or Path(p).suffix.lower() in PRIVATE_SUFFIXES
           for p in paths):
        raise RuntimeError('Manuscript or paper-only table in supplement')
    payload = {p: (ROOT/p).read_bytes() for p in paths}
    head = git('rev-parse', 'HEAD').decode().strip()
    changed = [p for p in FILES if not matches_head(p, payload[p])]
    if changed and not args.allow_uncommitted:
        raise RuntimeError('Source files differ from HEAD: ' + repr(changed))
    table_hashes = {name: sha((ROOT/'bfs_paper'/name).read_bytes().replace(b'\r\n', b'\n'))
                    for name in TABLES}
    manifest = {
        'format': 1,
        'scope': 'Current LexBFS Python prototype, test sources, exhaustive checkpoints and frozen timings',
        'status': ('LOCAL REVIEW CANDIDATE; NOT PUBLICLY PINNED' if not changed
                   else 'DEVELOPMENT BUILD; NOT COMMIT-CERTIFIED'),
        'source_commit': head,
        'source_files_matching_head': len(FILES) - len(changed),
        'source_files_total': len(FILES),
        'uncommitted_source_files': changed,
        'raw_file_count': len(raw),
        'runtime_retimed': False,
        'paper_data_sha256': sha(payload['bfs/paper_data5.json']),
        'workload_analysis_sha256': sha(payload['bfs/workload_analysis.json']),
        'table_sha256_lf': table_hashes,
        'files_sha256': {p: sha(payload[p]) for p in paths},
        'excluded': ['manuscript sources', 'paper-only table bodies', 'Lean proof packages',
                     'build caches', 'historical source-mismatched fringe audits'],
    }
    payload['SUPPLEMENT_MANIFEST.json'] = (json.dumps(manifest, indent=2) + '\n').encode('utf-8')
    out = (ROOT/args.output).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(out.suffix + '.tmp')
    with zipfile.ZipFile(tmp, 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for name, content in sorted(payload.items()):
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, content, compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=9)
    tmp.replace(out)
    with zipfile.ZipFile(out) as archive:
        assert set(archive.namelist()) == set(payload)
        assert all(archive.read(name) == content for name, content in payload.items())
    print(f'{out}: {len(payload)} members, {out.stat().st_size} bytes, sha256 {sha(out.read_bytes())}')
    print(manifest['status'])


if __name__ == '__main__':
    main()
