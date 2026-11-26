from pathlib import Path
import hashlib,json,subprocess,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from remote_audit import remote,OPTS,HOST
from resource_limits import require_memory_budget
require_memory_budget(history=False)
mode=sys.argv[1];attempt=int(sys.argv[2]);assert 1<=attempt<=12
if attempt>6:
    review=json.loads((here/'INITIALIZER_JOIN_STRATEGY_REVIEW.json').read_bytes())
    assert attempt in review['next_approach_submissions'] and review['after_submission']==6
    assert not review['counter_reset'] and not review['targets_weakened'] and review['resource_caps_unchanged']
    assert hashlib.sha256((here/'INITIALIZER_JOIN_STRATEGY_REVIEW.md').read_bytes()).hexdigest()==review['review_sha256']
    assert hashlib.sha256((here/'INITIALIZER_JOIN_REVIEW_SOURCES.json').read_bytes()).hexdigest()==review['source_snapshot_sha256']
    assert hashlib.sha256((here/'INITIALIZER_JOIN_TARGETS.json').read_bytes()).hexdigest()==review['frozen_target_sha256']
out=here/'evidence'/f'initializerjoin_{attempt:02d}'
folder=f'/home/morse/codex-bfs-paper-20261117-s04-initializerjoin-{attempt:02d}'
unit=Path(folder).name+'.service'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
if mode=='launch':
    assert not (out/'launch.json').exists()
    archive=out/'sources.zip'
    driver=here/'evidence/diagnostic_audit_driver_v7.py'
    manifest=json.loads((out/'sources.json').read_bytes())
    for item in manifest['sources'].values():assert sha(here/item['path'])==item['sha256']
    preflight=remote('''from pathlib import Path
import json,subprocess
p=Path(FOLDER)
assert p.parent==Path.home() and not p.exists()
running=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in running.splitlines() if l.split()),running
available=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
assert available>=12000000000
assert (Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean').is_file()
p.mkdir(mode=0o700)
print(json.dumps(dict(available_memory_bytes=available,folder=str(p))))
'''.replace('FOLDER',repr(folder)))
    for source,name in [(archive,'input.zip'),(driver,'audit_driver.py')]:
        subprocess.run(['scp',*OPTS,str(source),HOST+':'+folder+'/'+name],check=True,timeout=60)
    launched=remote('''import subprocess,json
folder=FOLDER;unit=UNIT
running=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in running.splitlines() if l.split())
cmd=['systemd-run','--user','--unit='+unit]
for p in ['MemoryMax=8000000000','MemorySwapMax=0','TasksMax=512','MemoryAccounting=yes','KillMode=control-group','OOMPolicy=kill','RuntimeMaxSec=3600','WorkingDirectory='+folder,'StandardOutput=append:'+folder+'/service.log','StandardError=append:'+folder+'/service.log']:cmd.append('--property='+p)
subprocess.run(cmd+['/usr/bin/python3',folder+'/audit_driver.py'],check=True,capture_output=True)
print(json.dumps(dict(launched=True,unit=unit)))
'''.replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
    record=dict(**launched,host=HOST,folder=folder,preflight=preflight,input_sha256=sha(archive),driver_sha256=sha(driver),diagnostic_only=True,acceptance_credit=False)
    (out/'launch.json').write_bytes((json.dumps(record,indent=2)+'\n').encode())
    print(json.dumps(record));sys.exit()
assert mode in ['observe','retrieve']
state=remote('''from pathlib import Path
import subprocess,json
p=Path(FOLDER)
status=dict(l.split('=',1) for l in subprocess.check_output(['systemctl','--user','show',UNIT,'--property=MainPID','--property=ActiveState','--property=SubState','--property=MemoryMax','--property=MemorySwapMax','--property=MemoryPeak'],text=True).splitlines())
def read(n):return json.loads((p/n).read_bytes()) if (p/n).is_file() else None
print(json.dumps(dict(unit=status,progress=read('progress.json'),failure=read('failure.json'),diagnostic=read('diagnostic.json'))))
'''.replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
(out/'observation.json').write_bytes((json.dumps(state,indent=2)+'\n').encode())
if mode=='observe':
    p=state['progress'] or {}
    print(json.dumps(dict(unit=state['unit'],stage=p.get('stage'),compiled_modules=len(p.get('compiled_modules',[])),current_module=p.get('current_module'),failed_modules=p.get('failed_modules',[]),failure_stage=(state['failure'] or {}).get('stage'))));sys.exit()
assert state['unit']['MainPID']=='0' and state['unit']['ActiveState'] in ['inactive','failed']
files=['service.log','progress.json','failure.json']
if state['diagnostic']:files.append('diagnostic.json')
for label in (state['failure'] or {}).get('failed_modules',[]):
    assert label.startswith('compile_') and label.replace('_','').isalnum()
    files.append(label+'.log')
for name in files:subprocess.run(['scp',*OPTS,HOST+':'+folder+'/'+name,str(out/name)],check=True,timeout=60)
if state['diagnostic']:
    d=state['diagnostic'];m=json.loads((out/'sources.json').read_bytes())
    assert d['source_sha256']=={n:e['sha256'] for n,e in m['sources'].items()}
    assert d['driver_sha256']==json.loads((out/'launch.json').read_bytes())['driver_sha256']
print(json.dumps(dict(retrieved=True,compile_only=bool(state['diagnostic']),failed_modules=(state['failure'] or {}).get('failed_modules',[]),acceptance_credit=False)))
