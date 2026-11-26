"""Verify the exact independent uniform-program candidate and both kernels.

Run only in the authorized isolated server workspace with its pinned,
previously verified dependency closure. This is not public-commit CI.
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
toolchain=Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
cg=next(line.split('::',1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
cgroup=Path('/sys/fs/cgroup')/cg.lstrip('/')
limits={key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max']!='max' and int(limits['memory.max'])<=8*1024**3
assert limits['memory.swap.max']=='0' and limits['pids.max']!='max' and int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(1024**3,1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE,(256*1024**2,256*1024**2))
build=json.loads((root/'uniform-build-report.json').read_text())
claim=(root/'UniformChallenge.lean').read_bytes()
assert hashlib.sha256(claim).hexdigest()==build['sha256']
assert len(claim.splitlines())==build['lines']<=1000 and len(claim)==build['bytes']<=102400
proof=json.loads((root/'extension_ProgramModels_ProgramPackages.json').read_text())
assert proof['success']
for row in proof['checks']:
    assert row['exit_code']==0
    assert hashlib.sha256((root/(row['module']+'.lean')).read_bytes()).hexdigest()==row['sha256']
config=json.loads((root/'uniform-comparator.json').read_text())
assert config['challenge_module']=='UniformChallenge' and config['solution_module']=='UniformSolution'
protected={**config,'external_kernels':{'nanoda':[str(toolchain/'bin/nanoda_bin')]}}
(root/'protected-uniform-comparator.json').write_text(json.dumps(protected,indent=2)+'\n')
cli=toolchain/'src/lean/lake/Lake/CLI/Check.lean'
cli_source=cli.read_text()
primitives=cli_source[cli_source.index('def primitiveTargets'):cli_source.index('def builtinTargets')]
primitives=re.findall(r'``([\w.]+)',re.sub(r'--[^\n]*','',primitives))
assert len(primitives)==26
targets=['Quot','Quot.mk','Quot.lift','Quot.ind']+config['theorem_names']+config['permitted_axioms']+primitives+config.get('definition_names',[])
environment=os.environ.copy()
environment['LEAN_PATH']=':'.join(map(str,[root/'package-build',root/'mathlib-build',Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
environment['PATH']=str(toolchain/'bin')+':'+environment.get('PATH','')
names=['UniformChallenge.lean','UniformSolution.lean','ProgramModels.lean','ProgramPackages.lean','uniform-comparator.json']
report=dict(success=False,whole_paper_complete=False,started=time.time(),limits=limits,
    cli_source_sha256=hashlib.sha256(cli_source.encode()).hexdigest(),
    sources={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in names},commands=[])
commands=[]
for name in ['UniformChallenge','UniformSolution']:
    commands.append(([str(toolchain/'bin/lean'),'-M','5500','-j','1','-o',str(root/'package-build'/(name+'.olean')),str(root/(name+'.lean'))],root/(name+'.log')))
for name in ['UniformChallenge','UniformSolution']:
    commands.append(([str(toolchain/'bin/leanexport'),name,'--',*targets],root/(name+'.ndjson')))
commands.append(([str(toolchain/'bin/lake'),'comparator','--config='+str(root/'protected-uniform-comparator.json'),
    '--challenge-from-export='+str(root/'UniformChallenge.ndjson'),
    '--solution-from-export='+str(root/'UniformSolution.ndjson')],root/'uniform-comparator.log'))
for command,output in commands:
    started=time.time()
    with output.open('w') as stream, (root/'uniform-command-stderr.log').open('w') as errors:
        done=subprocess.run(command,cwd=root,env=environment,stdout=stream,stderr=errors,timeout=240)
    report['commands'].append(dict(executable=Path(command[0]).name,exit_code=done.returncode,
        seconds=time.time()-started,output_bytes=output.stat().st_size))
    if done.returncode:
        print((root/'uniform-command-stderr.log').read_text(errors='replace')[-4000:],flush=True)
        if output.suffix!='.ndjson':
            print(output.read_text(errors='replace')[-6000:],flush=True)
        break
report.update(success=done.returncode==0,finished=time.time(),memory_peak=(cgroup/'memory.peak').read_text().strip())
(root/'uniform_verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report),flush=True)
if (root/'uniform-comparator.log').exists():
    print((root/'uniform-comparator.log').read_text()[-4000:],flush=True)
raise SystemExit(done.returncode)
