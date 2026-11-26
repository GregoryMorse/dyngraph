"""Parallel dependency-ordered compile of an LNF work tree (module-migration iterations).

Server-only helper for the migration (MODULE_MIGRATION_PLAN.md, M2-M5): it compiles
every ``LNF`` module of ``--root`` in import order with ``--jobs`` concurrent Lean
processes, each bounded by ``-M``, records one log per module, skips the importers
of failed modules, and writes ``STATUS.json``.  It is a diagnostic build only: the
acceptance evidence is the unchanged checker route (``tools/verify_remote.py``).
Run it only inside an enforced cgroup (systemd-run MemoryMax/MemorySwapMax/TasksMax).

    python3 tools/migration_build.py --root WORKTREE/lnf/formal --lean BIN/lean \
        --enum-lib ENUM/.lake/build/lib/lean --out DIR [--jobs 6] [--mem 1024]

Decoupled mode (``--deps-lib D --out-lib O``) compiles every module independently and
in parallel against the imports' ``.olean`` files in ``D`` (not the tree's own build),
writing outputs to ``O``.  Compiling a candidate file against the conservative build
isolates failures caused by that file's own choices; compiling it against the
candidates' decoupled outputs isolates failures caused by its imports' interfaces.
Both are diagnostics; the ordered build and the checker route remain the evidence.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

IMPORT = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$', re.M)
EXECUTED = ('LNF.AuditPart',)


def code(text: str) -> str:
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--.*', '', text)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', required=True)
    ap.add_argument('--lean', required=True)
    ap.add_argument('--enum-lib', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--jobs', type=int, default=6)
    ap.add_argument('--mem', type=int, default=1024)
    ap.add_argument('--retry-mem', type=int, default=4096)
    ap.add_argument('--incremental', action='store_true',
                    help='reuse a module only if it passed in the previous STATUS.json with the same source '
                         'hash and none of its local imports was recompiled in this run')
    ap.add_argument('--deps-lib', help='decoupled mode: import .olean files from this directory')
    ap.add_argument('--out-lib', help='decoupled mode: write outputs here')
    ap.add_argument('--only', help='decoupled mode: file with the module names to compile')
    a = ap.parse_args()
    root, out = Path(a.root).resolve(), Path(a.out).resolve()
    if a.deps_lib:
        return decoupled(a, root, out)
    (out / 'logs').mkdir(parents=True, exist_ok=True)
    lib = root / '.lake/build/lib/lean'
    files = [root / 'LNF.lean'] + sorted((root / 'LNF').rglob('*.lean'))
    mods = {}
    for p in files:
        name = '.'.join(p.relative_to(root).with_suffix('').parts)
        if name == 'LNF.Audit':  # wrapper of the executed parts; never compiled by the verifiers
            continue
        imps = [m for line in IMPORT.findall(code(p.read_text(encoding='utf-8'))) for m in line.split()]
        mods[name] = (p, imps)
    deps = {n: [m for m in imps if m in mods] for n, (_, imps) in mods.items()}
    status: dict[str, str] = {}
    hashes = {n: hashlib.sha256(p.read_bytes()).hexdigest() for n, (p, _) in mods.items()}
    prior = {}
    if a.incremental and (out / 'STATUS.json').is_file():
        old = json.loads((out / 'STATUS.json').read_text(encoding='utf-8'))
        prior = {n: old['source_sha256'].get(n) for n, v in old['status'].items() if v == 'ok'}
    reused = set()
    env = {'LEAN_PATH': f'{a.enum_lib}:{lib}', 'LANG': 'C.UTF-8', 'LC_ALL': 'C.UTF-8', 'PATH': '/usr/bin:/bin'}

    def compile_one(name: str, mem: int):
        p, _ = mods[name]
        rel = p.relative_to(root)
        olean = lib / rel.with_suffix('.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        if name.startswith(EXECUTED):
            cmd = [a.lean, '-M', str(mem), '-j1', str(rel)]
        else:
            c_out = root / '.lake/build/ir' / rel.with_suffix('.c')
            c_out.parent.mkdir(parents=True, exist_ok=True)
            cmd = [a.lean, '-M', str(mem), '-j1', str(rel), '-o', str(olean),
                   '-i', str(olean.with_suffix('.ilean')), '-c', str(c_out)]
        t = time.time()
        r = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, encoding='utf-8')
        (out / 'logs' / (name + '.log')).write_text(r.stdout + r.stderr, encoding='utf-8')
        text = (r.stdout + r.stderr).lower()
        # Lean's own `-M` allocation guard (elaborator or kernel); the cgroup cap is separate.
        oom = 'out of memory' in text or 'excessive memory consumption' in text
        return name, r.returncode, time.time() - t, oom

    pending = set(mods)
    running: dict = {}
    timings = {}
    retry = []
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        while pending or running:
            for n in sorted(pending):
                if len(running) >= a.jobs:
                    break
                ds = deps[n]
                if any(status.get(d) in ('failed', 'blocked') for d in ds):
                    status[n] = 'blocked'
                    pending.discard(n)
                    continue
                if all(status.get(d) == 'ok' for d in ds):
                    pending.discard(n)
                    if prior.get(n) == hashes[n] and all(d in reused for d in ds):
                        status[n] = 'ok'
                        reused.add(n)
                        continue
                    running[pool.submit(compile_one, n, a.mem)] = n
            if not running:
                if pending and any(all(status.get(d) == 'ok' for d in deps[n]) for n in pending):
                    continue
                if pending:
                    for n in pending:
                        status[n] = 'blocked'
                    pending.clear()
                break
            done, _ = cf.wait(list(running), return_when=cf.FIRST_COMPLETED)
            for f in done:
                n = running.pop(f)
                name, rc, dt, oom = f.result()
                timings[n] = round(dt, 2)
                if rc and oom:
                    retry.append(n)
                    name, rc, dt, oom = compile_one(n, a.retry_mem)
                status[n] = 'ok' if rc == 0 else 'failed'
                print(f'{status[n]:7} {dt:7.1f}s {n}', flush=True)
    counts = {k: sum(v == k for v in status.values()) for k in ('ok', 'failed', 'blocked')}
    result = {'counts': counts, 'modules': len(mods), 'reused_unchanged': len(reused),
              'retried_with_more_memory': retry,
              'failed': sorted(n for n, v in status.items() if v == 'failed'),
              'status': status, 'seconds': timings,
              'source_sha256': hashes}
    if any(hashlib.sha256(p.read_bytes()).hexdigest() != hashes[n] for n, (p, _) in mods.items()):
        raise RuntimeError('sources changed during the build')
    (out / 'STATUS.json').write_text(json.dumps(result, indent=1) + '\n', encoding='utf-8')
    print(json.dumps(counts), 'reused', len(reused), flush=True)
    return 0 if not counts['failed'] and not counts['blocked'] else 1


def decoupled(a, root: Path, out: Path) -> int:
    (out / 'logs').mkdir(parents=True, exist_ok=True)
    out_lib = Path(a.out_lib).resolve()
    files = [root / 'LNF.lean'] + sorted((root / 'LNF').rglob('*.lean'))
    mods = {}
    for p in files:
        name = '.'.join(p.relative_to(root).with_suffix('').parts)
        if name != 'LNF.Audit':
            mods[name] = p
    names = sorted(mods)
    if a.only:
        names = [n for n in Path(a.only).read_text(encoding='utf-8').split() if n in mods]
    env = {'LEAN_PATH': f'{a.enum_lib}:{Path(a.deps_lib).resolve()}', 'LANG': 'C.UTF-8',
           'LC_ALL': 'C.UTF-8', 'PATH': '/usr/bin:/bin'}

    def one(name):
        rel = mods[name].relative_to(root)
        olean = out_lib / rel.with_suffix('.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        cmd = [a.lean, '-M', str(a.mem), '-j1', str(rel)]
        if not name.startswith(EXECUTED):
            cmd += ['-o', str(olean), '-i', str(olean.with_suffix('.ilean'))]
        t = time.time()
        r = subprocess.run(cmd, cwd=root, env=env, capture_output=True, text=True, encoding='utf-8')
        (out / 'logs' / (name + '.log')).write_text(r.stdout + r.stderr, encoding='utf-8')
        return name, r.returncode, time.time() - t

    status, timings = {}, {}
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        for name, rc, dt in pool.map(one, names):
            status[name] = 'ok' if rc == 0 else 'failed'
            timings[name] = round(dt, 2)
            if rc:
                print(f'failed {dt:7.1f}s {name}', flush=True)
    counts = {k: sum(v == k for v in status.values()) for k in ('ok', 'failed')}
    (out / 'STATUS.json').write_text(json.dumps({'mode': 'decoupled', 'deps_lib': str(a.deps_lib),
        'counts': counts, 'failed': sorted(n for n, v in status.items() if v == 'failed'),
        'status': status, 'seconds': timings,
        'source_sha256': {n: hashlib.sha256(mods[n].read_bytes()).hexdigest() for n in names}}, indent=1) + '\n',
        encoding='utf-8')
    print(json.dumps(counts), flush=True)
    return 0 if not counts['failed'] else 1


if __name__ == '__main__':
    sys.exit(main())
