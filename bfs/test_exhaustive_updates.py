"""Checkpointed labelled loopless single-update / two-update coverage.

Every graph mask and ordered arc choice in the declared interval is tested.
No isomorphism reduction: Python container tie-breaking need not be equivariant.
Each branch starts from the ordinary static builder, and every intermediate
state is checked by the established three-layer validator. This does not
quantify over all valid initial orders or all hashable vertex implementations.
Run from anywhere; --start/--stop permit disjoint shards, --resume is hash-guarded.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from bfs_dec import _init_state, _validate_state, _apply_removal
from bfs_inc import _apply_addition


def hashes():
    names = ['graph.py', 'bfs/adjacency.py', 'bfs/bfs_tree.py', 'bfs/lex_cert.py',
             'bfs/bfs_lex.py', 'bfs/bfs_inc.py', 'bfs/bfs_dec.py',
             'bfs/test_exhaustive_updates.py']
    return {n: hashlib.sha256((ROOT / n).read_bytes()).hexdigest() for n in names}


def utc():
    return datetime.now(timezone.utc).isoformat()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--n', type=int, required=True)
    ap.add_argument('--depth', type=int, choices=[1, 2], default=1)
    ap.add_argument('--start', type=int, default=0)
    ap.add_argument('--stop', type=int)
    ap.add_argument('--checkpoint', type=Path, required=True)
    ap.add_argument('--resume', action='store_true')
    args = ap.parse_args()
    assert 2 <= args.n <= 5
    arcs = [(x, y) for x in range(1, args.n + 1)
            for y in range(1, args.n + 1) if x != y]
    stop = (1 << len(arcs)) if args.stop is None else args.stop
    assert 0 <= args.start < stop <= 1 << len(arcs)
    spec = dict(n=args.n, depth=args.depth, root=1, start=args.start,
                stop=stop, source_sha256=hashes(), loops=False,
                initial_order='static builder; integer vertices 1..n',
                python=sys.version)
    if args.resume:
        data = json.loads(args.checkpoint.read_text())
        assert data['spec'] == spec, 'checkpoint does not match this run'
        assert data['status'] in ('running', 'complete')
    else:
        assert not args.checkpoint.exists(), 'use --resume or a new checkpoint'
        data = dict(spec=spec, next_mask=args.start, counts={}, elapsed_seconds=0,
                    started_utc=utc(), status='running')
    args.checkpoint.parent.mkdir(parents=True, exist_ok=True)
    counts = Counter(data['counts'])
    start_clock = last_clock = time.perf_counter()
    prior_seconds = data['elapsed_seconds']

    def save():
        assert hashes() == spec['source_sha256'], 'tested source changed'
        data.update(counts=dict(counts), updated_utc=utc(),
                    elapsed_seconds=prior_seconds + time.perf_counter() - start_clock)
        tmp = args.checkpoint.with_suffix('.tmp')
        tmp.write_text(json.dumps(data, indent=2) + '\n', encoding='utf-8')
        tmp.replace(args.checkpoint)

    def apply(state, arc):
        x, y = arc
        kind = 'del' if y in state[0][x] else 'add'
        (_apply_removal if kind == 'del' else _apply_addition)(*state, x, y)
        _validate_state(*state, ctx=(args.n, mask, arc, kind))
        counts['validated_states'] += 1
        return kind

    save()
    for mask in range(data['next_mask'], stop):
        g = {v: set() for v in range(1, args.n + 1)}
        for i, (x, y) in enumerate(arcs):
            if mask & (1 << i):
                g[x].add(y)
        try:
            for arc1 in arcs:
                if args.depth == 1:
                    kind = apply(_init_state(g), arc1)
                    counts[kind] += 1
                else:
                    for arc2 in arcs:
                        state = _init_state(g)
                        k1 = apply(state, arc1)
                        k2 = apply(state, arc2)
                        counts[k1 + '_' + k2] += 1
                        counts['pairs'] += 1
            counts['graphs'] += 1
            data['next_mask'] = mask + 1
        except BaseException as exc:
            data.update(status='failed', failed_mask=mask, failure=repr(exc))
            save()
            raise
        if time.perf_counter() - last_clock >= 20:
            save()
            print(json.dumps({k: data[k] for k in ('next_mask', 'counts',
                                                   'elapsed_seconds')}), flush=True)
            last_clock = time.perf_counter()
    graph_count = stop - args.start
    assert counts['graphs'] == graph_count
    expected = graph_count * len(arcs) ** args.depth
    assert counts['validated_states'] == expected * args.depth
    if args.depth == 1:
        assert counts['add'] + counts['del'] == expected
    else:
        assert counts['pairs'] == expected
    data.update(status='complete', finished_utc=utc())
    save()
    print(json.dumps(data, indent=2), flush=True)


if __name__ == '__main__':
    main()
