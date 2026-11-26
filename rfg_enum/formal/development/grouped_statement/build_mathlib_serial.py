"""Compile a pinned standard-library closure serially with source-bound reuse."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

root=Path(__file__).resolve().parent
mathlib=root/'mathlib'
toolchain=Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
pin='c55e6e786f49471c72fbddbec5415808896aec1e'
cg=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=Path('/sys/fs/cgroup')/cg.lstrip('/')
limits={key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and limits['pids.max']!='max' and int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(128*1024**2,128*1024**2))
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=mathlib,text=True).strip()==pin
manifest=json.loads((mathlib/'lake-manifest.json').read_text())
paths=[mathlib]+[mathlib/'.lake/packages'/p['name'] for p in manifest['packages']]
environment=os.environ.copy()
environment['PATH']=str(toolchain/'bin')+':'+environment.get('PATH','')
environment['LEAN_SRC_PATH']=':'.join(str(p) for p in paths)
environment['LEAN_PATH']=str(root/'cache-tool')
inventory=root/'mathlib_count_dependencies.json'
if not inventory.exists():
    with (root/'inventory.log').open('w') as stream:
        done=subprocess.run([str(toolchain/'bin/lean'),'-M','4096','-j','1','--run',str(root/'MathlibInventory.lean')],
            cwd=mathlib,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=60)
    assert done.returncode==0,(root/'inventory.log').read_text()
rows={row['name']:row['dependencies'] for row in json.loads(inventory.read_text())}
order=[]
seen=set()
def visit(name):
    if name in seen:
        return
    seen.add(name)
    for dependency in rows.get(name,[]):
        visit(dependency)
    order.append(name)
for name in sorted(rows):
    visit(name)
output=root/'mathlib-build'
output.mkdir(exist_ok=True)
environment['LEAN_PATH']=str(output)+':'+str(root/'cache-tool')
statefile=root/'serial_build_report.json'
state=json.loads(statefile.read_text()) if statefile.exists() else dict(mathlib_pin=pin,completed={},limits=limits,segments=[])
assert state['mathlib_pin']==pin
started=time.time()
segment=dict(started=started,compiled=0)
state['segments'].append(segment)
state['success']=False
def save():
    state['memory_peak']=(cgroup/'memory.peak').read_text().strip()
    statefile.write_text(json.dumps(state,indent=2)+'\n')
def source(name):
    relative=Path(*name.split('.')).with_suffix('.lean')
    for directory in paths:
        if (directory/relative).is_file():
            return directory/relative
    raise FileNotFoundError(name)
try:
    for index,name in enumerate(order,1):
        path=source(name)
        target=output/Path(*name.split('.')).with_suffix('.olean')
        sha=hashlib.sha256(path.read_bytes()).hexdigest()
        if name in state['completed']:
            assert state['completed'][name]==sha and target.exists(),name
            continue
        if time.time()-started>480:
            state['bounded_segment_complete']=True
            break
        target.parent.mkdir(parents=True,exist_ok=True)
        state['current']=name
        save()
        with (root/'current-build.log').open('w') as stream:
            done=subprocess.run([str(toolchain/'bin/lean'),'-M','5500','-j','1','-o',str(target),str(path)],
                cwd=path.parents[len(name.split('.'))-1],env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=90)
        if done.returncode:
            state['failure']=dict(module=name,exit_code=done.returncode)
            print((root/'current-build.log').read_text()[-7000:],flush=True)
            raise RuntimeError(name)
        state['completed'][name]=sha
        segment['compiled']+=1
        save()
        if index%25==0:
            print(f'{index}/{len(order)} {name}',flush=True)
        if index%50==0:
            size=sum(p.stat().st_size for p in root.rglob('*') if p.is_file() and not p.is_symlink())
            state['workspace_bytes']=size
            assert size<=3*1024**3,'Owned dependency workspace exceeded 3 GiB'
    state['total_modules']=len(order)
    state['success']=all(name in state['completed'] for name in order)
    state['completed_required']=sum(name in state['completed'] for name in order)
finally:
    segment['finished']=time.time()
    save()
print(json.dumps(dict(success=state['success'],completed=state['completed_required'],total=len(order),segment=segment)),flush=True)
