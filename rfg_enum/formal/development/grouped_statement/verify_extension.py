"""One-at-a-time checks for the next mathematical statement modules."""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import sys
import time
root=Path(__file__).resolve().parent
modules=sys.argv[1:]
assert modules and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) for name in modules)
cg=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=Path('/sys/fs/cgroup')/cg.lstrip('/')
limits={key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and limits['pids.max']!='max' and int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,1024**3))
compiler=Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux/bin/lean')
environment=os.environ.copy()
environment['LEAN_PATH']=':'.join(map(str,[root/'package-build',root/'mathlib-build',Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
report=dict(success=False,limits=limits,checks=[],modules=modules,toolchain=subprocess.check_output([str(compiler),'--version'],text=True).strip())
try:
    for name in modules:
        source=root/(name+'.lean')
        row=dict(module=name,sha256=hashlib.sha256(source.read_bytes()).hexdigest(),started=time.time())
        report['checks'].append(row)
        with (root/(name+'.log')).open('w') as stream:
            done=subprocess.run([str(compiler),'-M','5500','-j','1','-o',str(root/'package-build'/(name+'.olean')),str(source)],cwd=root,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
        row.update(exit_code=done.returncode,seconds=time.time()-row['started'])
        print(name,done.returncode,flush=True)
        print((root/(name+'.log')).read_text()[-8000:],flush=True)
        if done.returncode:
            break
    else:
        report['success']=True
finally:
    report['memory_peak']=(cgroup/'memory.peak').read_text().strip()
    target='extension_'+hashlib.sha256('\n'.join(modules).encode()).hexdigest()[:16]+'.json'
    (root/target).write_text(json.dumps(report,indent=2)+'\n')
raise SystemExit(0 if report['success'] else 1)
