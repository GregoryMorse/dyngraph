"""Bind a separate Lean data-hole audit to one exact independently checked source.

Run on the authorized Linux server under the same memory/swap/task cgroup
limits. No mathematical proof, comparator or kernel setting is changed.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--prefix', required=True)
args = parser.parse_args()
assert re.fullmatch('[a-z][a-z0-9-]+', args.prefix)
root = Path(__file__).resolve().parent
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
comparison = json.loads((root/(args.prefix+'-comparison.json')).read_text())
assert comparison['success'] is True
module = comparison['protected_comparator']['challenge_module']
assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", module)
source = root/(module+'.lean')
assert sha(source) == comparison['sources'][source.name]
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup')/cg.lstrip('/')
limits = {key: (cgroup/key).read_text().strip() for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and 0 < int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0'
assert limits['pids.max'] != 'max' and 0 < int(limits['pids.max']) <= 64
compiler = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                'toolchain/lean-4.35.0-rc3-linux/bin/lean')
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str, [root/'package-build', root/'mathlib-build',
    Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
inspection = root/('InspectIndependent'+module+'.lean')
inspection.write_text('module\npublic meta import IndependentChallengeAudit\nimport all '+module+
    '\n#audit_independent '+module+' to "'+args.prefix+'-data-audit.json"\n')
report = dict(success=False, limits=limits, verifier_sha256=sha(Path(__file__)),
    challenge_sha256=sha(source), audit_source_sha256=sha(root/'IndependentChallengeAudit.lean'),
    inspection_sha256=sha(inspection), comparison_sha256=sha(root/(args.prefix+'-comparison.json')),
    commands=[])
try:
    for path in [root/'IndependentChallengeAudit.lean', inspection]:
        started = time.time()
        command = [str(compiler), '-M', '5500', '-j', '1', '-o',
            str(root/'package-build'/(path.stem+'.olean')), str(path)]
        done = subprocess.run(command, cwd=root, env=environment, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, timeout=180)
        print(done.stdout, flush=True)
        report['commands'].append(dict(module=path.stem, exit_code=done.returncode,
            seconds=time.time()-started))
        if done.returncode:
            raise SystemExit(done.returncode)
    assert sha(source) == report['challenge_sha256']
    data = json.loads((root/(args.prefix+'-data-audit.json')).read_text())
    assert data['module'] == module and data['no_computational_holes'] is True
    report['audit'] = data
    report['success'] = True
finally:
    report['memory_peak'] = int((cgroup/'memory.peak').read_text())
    (root/(args.prefix+'-data-audit-receipt.json')).write_text(json.dumps(report, indent=2)+'\n')
