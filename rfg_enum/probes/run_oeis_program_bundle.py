"""Run an exact-hashed five-file OEIS bundle without repository/data access.

This script is standalone so the same check can run in a capped server
directory containing only the public program files and a verification manifest.
"""
import argparse
import hashlib
import importlib
import json
from pathlib import Path
import sys
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('manifest', type=Path)
parser.add_argument('--report', type=Path, required=True)
parser.add_argument('--nmax', type=int)
parser.add_argument('--selector')
parser.add_argument('--progress-terms', action='store_true')
parser.add_argument('--require-cgroup', action='store_true')
args = parser.parse_args()
root = args.manifest.resolve().parent
manifest = json.loads(args.manifest.read_text())
report = dict(success=False, manifest_sha256=hashlib.sha256(args.manifest.read_bytes()).hexdigest(),
              modules_sha256=manifest['modules_sha256'], cases=[], started=time.time())
if args.require_cgroup:
    group = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
                 if line.startswith('0::'))
    cgroup = Path('/sys/fs/cgroup') / group.lstrip('/')
    limits = {key: (cgroup / key).read_text().strip()
              for key in ('memory.max', 'memory.swap.max', 'pids.max')}
    assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8*1024**3
    assert limits['memory.swap.max'] == '0' and limits['pids.max'] != 'max'
    assert int(limits['pids.max']) <= 64
    report['limits'] = limits


def save():
    if args.require_cgroup:
        report['memory_peak'] = (cgroup / 'memory.peak').read_text().strip()
    args.report.write_bytes((json.dumps(report, indent=2)+'\n').encode('utf-8'))


try:
    for filename, expected in manifest['modules_sha256'].items():
        assert Path(filename).name == filename and filename.endswith('.py')
        assert hashlib.sha256((root / filename).read_bytes()).hexdigest() == expected
    sys.path.insert(0, str(root))
    modules = {Path(filename).stem: importlib.import_module(Path(filename).stem)
               for filename in manifest['modules_sha256']}
    assert all(Path(module.__file__).resolve().parent == root for module in modules.values())
    assert not any(name == 'core' or name.startswith('rfg_enum') for name in sys.modules)
    report['all_five_modules_imported_from_clean_bundle'] = True
    save()
    cases = [case for case in manifest['cases']
             if args.selector is None or case['selector'] == args.selector]
    assert cases, 'No matching selector'
    for case in cases:
        nmax = min(case['nmax'], args.nmax) if args.nmax is not None else case['nmax']
        row = dict(selector=case['selector'], nmax=nmax, status='running', started=time.time())
        report['cases'].append(row)
        save()
        function = getattr(modules[case['module']], case['function'])
        if args.progress_terms:
            row['term_progress'] = []
            for bound in range(case['offset'], nmax+1):
                began = time.time()
                values = function(case['selector'], bound)
                assert list(values) == case['terms'][:bound-case['offset']+1]
                row['term_progress'].append(dict(through=bound, seconds=time.time()-began))
                save()
                print(case['selector'], 'through', bound, time.time()-began, flush=True)
        else:
            values = function(case['selector'], nmax)
        expected = case['terms'][:max(0, nmax-case['offset']+1)]
        assert list(values) == expected, (case['selector'], nmax, values, expected)
        assert not any(name == 'core' or name.startswith('rfg_enum') for name in sys.modules)
        row.update(status='passed', terms_checked=len(values), seconds=time.time()-row['started'])
        save()
        print(case['selector'], nmax, len(values), row['seconds'], flush=True)
    report['success'] = True
except BaseException as error:
    report['error'] = type(error).__name__ + ': ' + str(error)
    raise
finally:
    report['finished'] = time.time()
    save()
