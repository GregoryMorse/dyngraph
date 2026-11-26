"""Audit the profile statement under the existing server cap, serially."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import time

root = Path(__file__).resolve().parent
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
limits = {key: (cgroup / key).read_text().strip()
          for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8 * 1024**3
assert limits['memory.swap.max'] == '0' and limits['pids.max'] != 'max' and int(limits['pids.max']) <= 64
compiler = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                'toolchain/lean-4.35.0-rc3-linux/bin/lean')
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str, [root / 'package-build', root / 'mathlib-build']))
started = time.time()
with (root / 'transfer-data-audit.log').open('w') as stream:
    done = subprocess.run([str(compiler), '-M', '2000', '-j', '1', str(root / 'AuditTransfer.lean')],
                          cwd=root, env=environment, stdout=stream,
                          stderr=subprocess.STDOUT, timeout=90)
report = dict(exit_code=done.returncode, seconds=time.time() - started, limits=limits,
              memory_peak=(cgroup / 'memory.peak').read_text().strip(),
              sources={name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                       for name in ['AuditTransfer.lean', 'TransferChallenge.lean']})
(root / 'transfer_data_audit_verification.json').write_text(json.dumps(report, indent=2) + '\n')
raise SystemExit(done.returncode)
