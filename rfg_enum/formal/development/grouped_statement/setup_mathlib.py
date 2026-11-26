"""Isolated, pinned public Mathlib setup; one compiler at a time, bounded disk.

No existing research workspace, goal, source tree or global cache is changed.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import time

root=Path(__file__).resolve().parent
pin='c55e6e786f49471c72fbddbec5415808896aec1e'
toolchain=Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
cg=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=Path('/sys/fs/cgroup')/cg.lstrip('/')
limits={key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and limits['pids.max']!='max' and int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(128*1024**2,128*1024**2))
environment=os.environ.copy()
environment['PATH']=str(toolchain/'bin')+':'+environment.get('PATH','')
environment['LEAN_NUM_THREADS']='1'
report=dict(kind='isolated_mathlib_dependency_setup',started=time.time(),limits=limits,
            mathlib_pin=pin,commands=[],success=False,one_compiler_at_a_time=True)
def save():
    report['memory_peak']=(cgroup/'memory.peak').read_text().strip()
    (root/'setup_report.json').write_text(json.dumps(report,indent=2)+'\n')
def size():
    return sum(p.stat().st_size for p in root.rglob('*') if p.is_file() and not p.is_symlink())
def run(command,cwd=root,timeout=150):
    index=len(report['commands'])
    log=root/f'step-{index:02d}.log'
    print('RUN',index,command[0],flush=True)
    started=time.time()
    with log.open('w') as stream:
        process=subprocess.Popen(command,cwd=cwd,env=environment,stdout=stream,stderr=subprocess.STDOUT)
        try:
            last=started
            while process.poll() is None:
                if time.time()-started>timeout:
                    process.kill()
                    raise TimeoutError(command)
                if time.time()-last>15:
                    used=size()
                    if used>3*1024**3:
                        process.kill()
                        raise RuntimeError('Owned dependency workspace exceeded 3 GiB disk cap')
                    last=time.time()
                time.sleep(.2)
        finally:
            process.wait(timeout=10)
    report['commands'].append(dict(argv=command,exit_code=process.returncode,seconds=time.time()-started))
    save()
    if process.returncode:
        print(log.read_text(errors='replace')[-5000:],flush=True)
        raise RuntimeError(f'Failed setup command {index}')
def git(*args,cwd=root):
    return subprocess.check_output(['git','-c','gc.auto=0','-c','pack.threads=2',*args],cwd=cwd,text=True).strip()
try:
    mathlib=root/'mathlib'
    if not mathlib.exists():
        run(['git','-c','gc.auto=0','-c','pack.threads=2','clone','--depth=1','--single-branch',
             '--branch=v4.35.0-rc3','https://github.com/leanprover-community/mathlib4.git',str(mathlib)])
    assert git('rev-parse','HEAD',cwd=mathlib)==pin
    assert (mathlib/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0-rc3'
    manifest=json.loads((mathlib/'lake-manifest.json').read_text())
    paths=[mathlib]
    for package in manifest['packages']:
        assert package['type']=='git'
        url,rev=package['url'],package['rev']
        assert re.fullmatch(r'https://github.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?',url)
        assert re.fullmatch(r'[a-f0-9]{40}',rev)
        directory=mathlib/'.lake/packages'/package['name']
        if not directory.exists():
            directory.mkdir(parents=True)
            run(['git','init','-q',str(directory)])
            run(['git','-C',str(directory),'remote','add','origin',url])
            run(['git','-c','gc.auto=0','-c','pack.threads=2','-C',str(directory),'fetch','--depth=1','origin',rev])
            run(['git','-C',str(directory),'checkout','--detach','FETCH_HEAD'])
        assert git('rev-parse','HEAD',cwd=directory)==rev
        paths.append(directory)
    output=root/'cache-tool'
    output.mkdir(exist_ok=True)
    environment['LEAN_PATH']=str(output)
    environment['LEAN_SRC_PATH']=':'.join(str(p) for p in paths)
    completed=set()
    def locate(name):
        relative=Path(*name.split('.')).with_suffix('.lean')
        for directory in paths:
            source=directory/relative
            if source.is_file():
                return source
        raise FileNotFoundError(name)
    def compile(name):
        if name in completed:
            return
        source=locate(name)
        for dependency in re.findall(r'(?m)^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(\S+)',source.read_text()):
            if dependency in ('Lean','Lake','Init','Std') or dependency.startswith(('Lean.','Lake.','Init.','Std.')):
                continue
            compile(dependency)
        target=output/Path(*name.split('.')).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        run([str(toolchain/'bin/lean'),'-M','4096','-j','1','-o',str(target),str(source)],cwd=mathlib)
        completed.add(name)
    compile('Cache.Hashing')
    target=mathlib/'Mathlib/SetTheory/Cardinal/Finite.lean'
    assert target.exists(),target
    # Cache.Hashing is used only to discover the exact source import closure.
    # No cache download, transport relay, global tool or TLS setting is used.
    report.update(success=True,finished=time.time(),workspace_bytes=size(),compiled_cache_modules=len(completed),
                  manifest_sha256=hashlib.sha256((mathlib/'lake-manifest.json').read_bytes()).hexdigest())
except Exception as error:
    report['failure']=repr(error)
    raise
finally:
    save()
print(json.dumps({k:v for k,v in report.items() if k!='commands'}),flush=True)
