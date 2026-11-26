"""Extend the pinned cache serially for the standard determinant interface.

Old drivers and receipts are unchanged. Reuse is source-hash checked; this
job has its own state and logs. Hard caps: 8 GiB/no swap/64 tasks externally,
one compiler, 90 seconds/module, eight-minute segments, 3 GiB dependency
output cache and the existing 12 GiB whole-workspace safety guard.
"""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

ROOT = Path(__file__).resolve().parent
MATHLIB = ROOT/'mathlib'
TOOLCHAIN = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
PIN = 'c55e6e786f49471c72fbddbec5415808896aec1e'
sha = lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
cg = next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup')/cg.lstrip('/')
limits = {key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and 0<int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and 0<int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,256*1024**2))
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=MATHLIB,text=True).strip()==PIN
assert (MATHLIB/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0-rc3'
manifest = json.loads((MATHLIB/'lake-manifest.json').read_text())
paths = [MATHLIB]+[MATHLIB/'.lake/packages'/row['name'] for row in manifest['packages']]
environment = os.environ.copy()
environment['PATH'] = str(TOOLCHAIN/'bin')+':'+environment.get('PATH','')
environment['LEAN_SRC_PATH'] = ':'.join(str(path) for path in paths)
environment['LEAN_PATH'] = str(ROOT/'cache-tool')
inventory = ROOT/'DeterminantMathlibInventory.lean'
with (ROOT/'determinant-inventory.log').open('w') as stream:
    done = subprocess.run([str(TOOLCHAIN/'bin/lean'),'-M','4096','-j','1','--run',str(inventory)],
        cwd=MATHLIB,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=60)
assert done.returncode==0,(ROOT/'determinant-inventory.log').read_text()[-5000:]
data = ROOT/'determinant_mathlib_dependencies.json'
rows = {row['name']:row['dependencies'] for row in json.loads(data.read_text())}
order,seen = [],set()
def visit(name):
    if name in seen:return
    seen.add(name)
    for dependency in rows.get(name,[]):visit(dependency)
    order.append(name)
for name in sorted(rows):visit(name)
output = ROOT/'mathlib-build'
environment['LEAN_PATH'] = str(output)+':'+str(ROOT/'cache-tool')
statefile = ROOT/'determinant_library_build.json'
if statefile.exists():
    state = json.loads(statefile.read_text())
else:
    seed = ROOT/'serial_build_report.json'
    prior = json.loads(seed.read_text())
    assert prior['mathlib_pin']==PIN
    state = dict(mathlib_pin=PIN,completed=dict(prior['completed']),segments=[],seed_sha256=sha(seed))
assert state['mathlib_pin']==PIN
started = time.time()
segment = dict(started=started,compiled=0,reused=0)
state['segments'].append(segment)
state.update(success=False,limits=limits,driver_sha256=sha(Path(__file__)),
    inventory_source_sha256=sha(inventory),inventory_sha256=sha(data),total_modules=len(order))
def save():
    state['memory_peak'] = (cgroup/'memory.peak').read_text().strip()
    statefile.write_text(json.dumps(state,indent=2)+'\n')
def source(name):
    relative = Path(*name.split('.')).with_suffix('.lean')
    return next(path/relative for path in paths if (path/relative).is_file())
def disk_guard():
    cache = sum(path.stat().st_size for path in output.rglob('*') if path.is_file() and not path.is_symlink())
    whole = sum(path.stat().st_size for path in ROOT.rglob('*') if path.is_file() and not path.is_symlink())
    state.update(dependency_cache_bytes=cache,workspace_bytes=whole)
    assert cache<=3*1024**3,'Dependency output cache exceeded 3 GiB'
    assert whole<=12*1024**3,'Enum workspace exceeded its existing 12 GiB safety guard'
try:
    disk_guard()
    for name in order:
        path = source(name)
        target = output/Path(*name.split('.')).with_suffix('.olean')
        digest = sha(path)
        if name in state['completed']:
            assert state['completed'][name]==digest and target.is_file(),name
            segment['reused'] += 1
            continue
        if time.time()-started>480:break
        target.parent.mkdir(parents=True,exist_ok=True)
        state['current'] = name
        save()
        with (ROOT/'determinant-current-build.log').open('w') as stream:
            done = subprocess.run([str(TOOLCHAIN/'bin/lean'),'-M','5500','-j','1','-o',str(target),str(path)],
                cwd=path.parents[len(name.split('.'))-1],env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=90)
        assert done.returncode==0,(name,(ROOT/'determinant-current-build.log').read_text()[-5000:])
        state['completed'][name] = digest
        segment['compiled'] += 1
        save()
        if segment['compiled']%10==0:
            disk_guard()
            print(name,segment,flush=True)
    state['completed_required'] = sum(name in state['completed'] for name in order)
    state['success'] = state['completed_required']==len(order)
finally:
    segment['finished'] = time.time()
    save()
print(json.dumps(dict(success=state['success'],completed=state['completed_required'],total=len(order),segment=segment)),flush=True)
