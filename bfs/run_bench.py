"""Run the paper campaign with source-checked, per-worker checkpoints.

Usage: python bfs/run_bench.py [--resume]
Without --resume every worker is run again. A resumed run accepts only
records listed in bench_checkpoint.json with matching content and sources.
All measurements retain bench_paper.py's process-isolated protocol.
"""

from pathlib import Path
from datetime import datetime, timezone
import contextlib
import gzip
import hashlib
import json
import sys
import traceback

import bench_paper as bench

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = ROOT / 'bfs/bench_checkpoint.json'
SOURCES = ['graph.py'] + ['bfs/' + name for name in (
    'adjacency.py', 'bfs_tree.py', 'lex_cert.py', 'bfs_inc.py', 'bfs_dec.py',
    'bfs_lex.py', 'bench_paper.py', 'run_bench.py')]


def sources():
    return {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in SOURCES}


def digest(record):
    return hashlib.sha256(json.dumps(record, sort_keys=True).encode()).hexdigest()


def main():
    if sys.argv[1:] not in ([], ['--resume']):
        raise SystemExit(__doc__)
    hashes = sources()
    if '--resume' in sys.argv:
        state = json.loads(CHECKPOINT.read_text())
        if state['source_sha256'] != hashes:
            raise RuntimeError('Sources differ from checkpoint; start a fresh campaign.')
    else:
        state = dict(source_sha256=hashes, records={},
                     started_utc=datetime.now(timezone.utc).isoformat())
    state['last_resumed_utc'] = datetime.now(timezone.utc).isoformat()

    def save():
        temporary = CHECKPOINT.with_suffix('.json.tmp')
        temporary.write_text(json.dumps(state, indent=2) + '\n')
        temporary.replace(CHECKPOINT)

    worker = bench.run_worker
    dump = bench.dump_raw

    def checkpoint_worker(fam, n, seed, mode, num_ops):
        if sources() != hashes:
            raise RuntimeError('Sources changed during campaign.')
        saved_mode = 'order' if mode == 'rebord' else mode
        name = f'{fam}-n{n}-s{seed:02d}-{saved_mode}.json.gz'
        path = ROOT / 'bfs/raw' / name
        key = f'{name}:{num_ops}'
        if key in state['records']:
            with gzip.open(path, 'rt') as f:
                record = json.load(f)
            if digest(record) != state['records'][key]['sha256_json']:
                raise RuntimeError('Checkpoint content mismatch: ' + name)
            return record
        print('Running', name, flush=True)
        record = worker(fam, n, seed, mode, num_ops)
        dump(f'{fam}-n{n}', seed, saved_mode, record)
        state['records'][key] = dict(sha256_json=digest(record),
                                    finished_utc=datetime.now(timezone.utc).isoformat())
        save()
        return record

    bench.run_worker = checkpoint_worker
    save()
    with (ROOT / 'bfs/round10.log').open('a', encoding='utf-8') as log:
        with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
            try:
                print('\nResumable campaign:', state['last_resumed_utc'], flush=True)
                bench.main()
                data_path = ROOT / 'bfs/paper_data5.json'
                data = json.loads(data_path.read_text())
                data['meta']['started_utc'] = state['started_utc']
                data['meta']['source_sha256'] = hashes
                data['meta']['checkpoint_note'] = state.get('origin_note',
                    'Worker results checkpointed with JSON content and source hashes.')
                data_path.write_text(json.dumps(data, indent=2) + '\n')
                state['finished_utc'] = datetime.now(timezone.utc).isoformat()
                save()
            except BaseException:
                traceback.print_exc()
                raise


if __name__ == '__main__':
    main()
