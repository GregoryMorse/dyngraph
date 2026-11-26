"""Serial kernel check of the shared inventory-algebra replacement on .78.

This is a development bridge check, not an independent Comparator receipt or
a claim that the complete whole-paper Challenge is finished.
"""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
toolchain = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/'
                 'toolchain/lean-4.35.0-rc3-linux')
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
limits = {key: (cgroup/key).read_text().strip()
          for key in ('memory.max', 'memory.swap.max', 'pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0'
assert limits['pids.max'] != 'max' and int(limits['pids.max']) <= 64
resource.setrlimit(resource.RLIMIT_STACK, (1024**3, 1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE, (128*1024**2, 128*1024**2))
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join(map(str, [root/'package-build', root/'mathlib-build',
    Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
names = ['InventoryFiniteSums', 'InventoryAlgebraModels', 'InventoryAlgebraPackages',
         'InventoryOrbitModels', 'InventoryOrbitPackages', 'InventoryEndpointModels',
         'InventoryEndpointPackages', 'InspectInventory']
report = dict(success=False, whole_paper_complete=False, started=time.time(), limits=limits,
    sources={name+'.lean': hashlib.sha256((root/(name+'.lean')).read_bytes()).hexdigest()
             for name in names},
    verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), commands=[])
try:
    for name in names:
        command = [str(toolchain/'bin/lean'), '-M', '5500', '-j', '1', '-o',
                   str(root/'package-build'/(name+'.olean')), str(root/(name+'.lean'))]
        started = time.time()
        output = root/(name+'.log')
        with output.open('w') as stream:
            done = subprocess.run(command, cwd=root, env=env, stdout=stream,
                                  stderr=subprocess.STDOUT, timeout=240)
        report['commands'].append(dict(argv=command, exit_code=done.returncode,
            seconds=time.time()-started, output_bytes=output.stat().st_size))
        print(output.read_text(errors='replace')[-7000:], flush=True)
        if done.returncode:
            raise SystemExit(done.returncode)
    report['success'] = True
finally:
    report['finished'] = time.time()
    report['memory_peak'] = (cgroup/'memory.peak').read_text().strip()
    (root/'inventory_algebra_verification.json').write_text(json.dumps(report, indent=2)+'\n')
