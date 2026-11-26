"""Run pinned core Comparator and both kernels on already separate exports.

Only the grouped mathematical fragment is checked. This cannot certify the
whole paper or replace the separately authorized public-commit workflow.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import resource
import subprocess
import time

root = Path(__file__).resolve().parent
cg = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines()
          if line.startswith('0::'))
cgroup = Path('/sys/fs/cgroup') / cg.lstrip('/')
limits = {key:(cgroup/key).read_text().strip() for key in ('memory.max','memory.swap.max','pids.max')}
assert limits['memory.max'] != 'max' and int(limits['memory.max']) <= 8*1024**3
assert limits['memory.swap.max']=='0'
assert limits['pids.max']!='max' and int(limits['pids.max'])<=64
resource.setrlimit(resource.RLIMIT_STACK,(1024**3,1024**3))
resource.setrlimit(resource.RLIMIT_FSIZE,(256*1024**2,256*1024**2))
toolchain = Path('/home/morse/cryptoqubo-formal/cryptoqubo-formal-20261006T111153Z-4e765d47/toolchain/lean-4.35.0-rc3-linux')
cli = toolchain/'src/lean/lake/Lake/CLI/Check.lean'
cli_source = cli.read_text()
primitive_source = cli_source[cli_source.index('def primitiveTargets'):cli_source.index('def builtinTargets')]
primitive_source = re.sub(r'--[^\n]*','',primitive_source)
primitives = re.findall(r'``([\w.]+)',primitive_source)
assert len(primitives)==26,primitives
config=json.loads((root/'expanded-comparator.json').read_text())
protected={**config,'external_kernels':{'nanoda':[str(toolchain/'bin/nanoda_bin')]}}
(root/'protected-expanded-comparator.json').write_text(json.dumps(protected,indent=2)+'\n')
targets=['Quot','Quot.mk','Quot.lift','Quot.ind']+config['theorem_names']+config['permitted_axioms']+primitives+config.get('definition_names',[])
environment=os.environ.copy()
environment['LEAN_PATH']=':'.join(map(str,[root/'package-build',root/'mathlib-build',Path('/home/morse/dyngraph-enum-publication-20261030/.lake/publication-port/lib')]))
environment['PATH']=str(toolchain/'bin')+':'+environment.get('PATH','')
report=dict(kind='grouped_mathematical_fragment_official_core_comparator',whole_paper_interface_complete=False,
            started=time.time(),limits=limits,cli_source_sha256=hashlib.sha256(cli_source.encode()).hexdigest(),
            export_targets=targets,commands=[],sources={name:hashlib.sha256((root/name).read_bytes()).hexdigest()
                for name in ('ExpandedChallenge.lean','ExpandedSolution.lean','CountingModels.lean',
                             'CountingPackages.lean','MathlibAdapter.lean','PopulationSums.lean',
                             'WeightedModels.lean','WeightedPackages.lean','ProtectedModels.lean',
                             'ProtectedPackages.lean','GeometryModels.lean','GeometryPackages.lean',
                             'UEEModels.lean','UEEPackages.lean','TerminalModels.lean','TerminalPackages.lean',
                             'expanded-comparator.json')})
commands=[]
for module in ('ExpandedChallenge','ExpandedSolution'):
    commands.append(([str(toolchain/'bin/leanexport'),module,'--',*targets],root/(module+'.ndjson'),root/(module+'-export.log')))
commands.append(([str(toolchain/'bin/lake'),'comparator','--config='+str(root/'protected-expanded-comparator.json'),
                  '--challenge-from-export='+str(root/'ExpandedChallenge.ndjson'),
                  '--solution-from-export='+str(root/'ExpandedSolution.ndjson')],root/'expanded-comparator.log',None))
for command,output,error in commands:
    started=time.time()
    with output.open('w') as stream:
        if error:
            with error.open('w') as errors:
                done=subprocess.run(command,cwd=root,env=environment,stdout=stream,stderr=errors,timeout=240)
        else:
            done=subprocess.run(command,cwd=root,env=environment,stdout=stream,stderr=subprocess.STDOUT,timeout=240)
    report['commands'].append(dict(executable=Path(command[0]).name,exit_code=done.returncode,
                                   seconds=time.time()-started,output_bytes=output.stat().st_size))
    if done.returncode:
        print((error or output).read_text(errors='replace')[-5000:],flush=True)
        break
report.update(success=done.returncode==0,finished=time.time(),memory_peak=(cgroup/'memory.peak').read_text().strip())
(root/'expanded_comparison_report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='export_targets'}),flush=True)
if (root/'expanded-comparator.log').exists():
    print((root/'expanded-comparator.log').read_text()[-5000:],flush=True)
raise SystemExit(done.returncode)
