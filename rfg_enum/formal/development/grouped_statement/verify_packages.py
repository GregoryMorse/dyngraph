"""Serial proof checks against the source-built, exactly pinned dependencies."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
toolchain = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
oldlib = Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')
cg = next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
limits = {key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max'] == '0' and limits['pids.max'] != 'max'
assert json.loads((root/'serial_build_report.json').read_text())['success']
resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,256*1024**2))
output = root/'package-build'
output.mkdir(exist_ok=True)
environment = os.environ.copy()
environment['LEAN_PATH'] = ':'.join(map(str,[output,root/'mathlib-build',oldlib]))
report = dict(success=False,limits=limits,toolchain=subprocess.check_output([str(toolchain/'bin/lean'),'--version'],text=True).strip(),checks=[])
try:
    for name in ['CountingModels','MathlibAdapter','CountingPackages']:
        path=root/(name+'.lean')
        row=dict(module=name,source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),started=time.time())
        report['checks'].append(row)
        with (root/(name+'.log')).open('w') as stream:
            result=subprocess.run([str(toolchain/'bin/lean'),'-M','5500','-j','1','-o',str(output/(name+'.olean')),str(path)],cwd=root,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
        row.update(exit_code=result.returncode,seconds=time.time()-row['started'])
        print(name,result.returncode,flush=True)
        print((root/(name+'.log')).read_text()[-10000:],flush=True)
        if result.returncode:
            break
    else:
        report['success']=True
finally:
    report['memory_peak']=(cgroup/'memory.peak').read_text().strip()
    (root/'package_verification.json').write_text(json.dumps(report,indent=2)+'\n')
raise SystemExit(0 if report['success'] else 1)
