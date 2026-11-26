"""Compile the independent statement, then run the official bundled comparator."""
from pathlib import Path
import hashlib
import json
import os
import resource
import subprocess
import sys
import time

root=Path(__file__).resolve().parent
build=json.loads((root/'expanded-build-report.json').read_text())
assert not build['whole_paper_complete']
claim=(root/'ExpandedChallenge.lean').read_bytes()
assert hashlib.sha256(claim).hexdigest()==build['sha256'], 'stale Challenge input'
assert len(claim.splitlines())==build['lines']<=1000
assert len(claim)==build['bytes']<=102400
config=json.loads((root/'expanded-comparator.json').read_text())
assert config['challenge_module']=='ExpandedChallenge' and config['solution_module']=='ExpandedSolution'
toolchain=Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
cg=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=Path('/sys/fs/cgroup')/cg.lstrip('/')
limits={key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and limits['pids.max']!='max' and int(limits['pids.max'])<=64
previous=json.loads((root/'package_verification.json').read_text())
assert previous['success']
for row in previous['checks']:
    assert hashlib.sha256((root/(row['module']+'.lean')).read_bytes()).hexdigest()==row['source_sha256']
extra=json.loads((root/'extension_PopulationSums_WeightedModels_WeightedPackages_ProtectedModels_ProtectedPackages_GeometryModels_GeometryPackages_UEEModels_UEEPackages.json').read_text())
assert extra['success']
for row in extra['checks']:
    current=hashlib.sha256((root/(row['module']+'.lean')).read_bytes()).hexdigest()
    if current!=row['sha256']:
        update=json.loads((root/('extension_'+row['module']+'.json')).read_text())
        assert update['success']
        assert any(r['module']==row['module'] and r['sha256']==current and r['exit_code']==0 for r in update['checks'])
fans=json.loads((root/'extension_TerminalModels_TerminalPackages.json').read_text())
assert fans['success']
for row in fans['checks']:
    assert hashlib.sha256((root/(row['module']+'.lean')).read_bytes()).hexdigest()==row['sha256']
resource.setrlimit(resource.RLIMIT_STACK,(256*1024**2,1024**3))
environment=os.environ.copy()
environment['LEAN_PATH']=':'.join(map(str,[root/'package-build',root/'mathlib-build',Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
report=dict(success=False,whole_paper_complete=False,limits=limits,checks=[])
try:
    for name in ['ExpandedChallenge','ExpandedSolution']:
        source=root/(name+'.lean')
        row=dict(module=name,source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),started=time.time())
        report['checks'].append(row)
        with (root/(name+'.log')).open('w') as stream:
            done=subprocess.run([str(toolchain/'bin/lean'),'-M','5500','-j','1','-o',str(root/'package-build'/(name+'.olean')),str(source)],cwd=root,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=180)
        row.update(exit_code=done.returncode,seconds=time.time()-row['started'])
        print(name,done.returncode,flush=True)
        print((root/(name+'.log')).read_text()[-9000:],flush=True)
        if done.returncode:
            break
    else:
        report['success']=True
finally:
    report['memory_peak']=(cgroup/'memory.peak').read_text().strip()
    (root/'expanded_verification.json').write_text(json.dumps(report,indent=2)+'\n')
if report['success']:
    raise SystemExit(subprocess.run([sys.executable,str(root/'compare_expanded_fragment.py')],cwd=root,timeout=540).returncode)
raise SystemExit(1)
