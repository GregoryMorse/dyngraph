"""Numbered BFS development compilation; NEVER a paper-acceptance receipt.

Reuse only an exact hash-verified, freshly kernel-accepted dependency closure.
Every diagnostic consumes a submission number. Acceptance still uses the
unchanged request-v2 driver with exact types, axioms and fresh imported kernel.
"""
from pathlib import Path
import argparse,hashlib,json,subprocess,sys,zipfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import check_reviewed_attempt
from math_round import verify_accepted_record
import remote_audit

sha=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads(p.read_bytes())

def main():
    require_memory_budget(history=False)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--profile',type=Path,required=True)
    ap.add_argument('--attempt',type=int,required=True)
    args=ap.parse_args()
    profile=read(args.profile)
    if profile['card']=='cleanuptail':
        assert profile['prefix']=='CLEANUP_TAIL' and 7<=args.attempt<=12
        dependency='ACTIVE_JOIN_ACCEPTED.json'
        cache='activejoin_10'
        cache_folder='codex-bfs-paper-20261116-s04-activejoin-10'
    elif profile['card']=='cachejoin':
        assert profile['prefix']=='CACHE_JOIN' and 1<=args.attempt<=12
        dependency='BOUNDARY_JOIN_ACCEPTED.json'
        cache='boundaryjoin_10'
        cache_folder='codex-bfs-paper-20261116-s04-boundaryjoin-10'
    elif profile['card']=='historytime':
        assert profile['prefix']=='HISTORY_TIME' and 1<=args.attempt<=6
        dependency='CACHE_JOIN_ACCEPTED.json'
        cache='cachejoin_08'
        cache_folder='codex-bfs-paper-20261116-s04-cachejoin-08'
    elif profile['card']=='initialdiscovery':
        assert profile['prefix']=='INITIAL_DISCOVERY' and 1<=args.attempt<=12
        dependency='REGISTRATION_BATCH_ACCEPTED.json'
        cache='registrationbatch_05'
        cache_folder='codex-bfs-paper-20261117-s04-registrationbatch-05'
    elif profile['card']=='initialsearch':
        assert profile['prefix']=='INITIAL_SEARCH' and 1<=args.attempt<=12
        dependency='REGISTRATION_BATCH_ACCEPTED.json'
        cache='registrationbatch_05'
        cache_folder='codex-bfs-paper-20261117-s04-registrationbatch-05'
    elif profile['card']=='registrationbatch':
        assert profile['prefix']=='REGISTRATION_BATCH' and 1<=args.attempt<=6
        dependency='REGISTRATION_MEAN_ACCEPTED.json'
        cache='registrationmean_09'
        cache_folder='codex-bfs-paper-20261116-s04-registrationmean-09'
    elif profile['card']=='registrationmean':
        assert profile['prefix']=='REGISTRATION_MEAN' and 1<=args.attempt<=12
        dependency='HISTORY_TIME_ACCEPTED.json'
        cache='historytime_03'
        cache_folder='codex-bfs-paper-20261116-s04-historytime-03'
    else:
        assert profile['card']=='boundaryjoin' and profile['prefix']=='BOUNDARY_JOIN' and 1<=args.attempt<=12
        dependency='CLEANUP_TAIL_ACCEPTED.json'
        cache='cleanuptail_11'
        cache_folder='codex-bfs-paper-20261116-s04-cleanuptail-11'
    check_reviewed_attempt(profile['card'],args.attempt)
    from evidence_storage import activate_history
    history=activate_history()
    base=verify_accepted_record(HERE/dependency)
    history.close()
    base_launch=read(HERE/'evidence'/cache/'launch.json')
    manifest=read(HERE/(profile['prefix']+'_SOURCES.json'))
    manifest['reuse_fresh_dependencies']=dict(folder=base_launch['folder'],input_sha256=base_launch['input_sha256'],
        result_sha256=sha((ROOT/base['result_path']).read_bytes()))
    driver=(HERE/'evidence/request_audit_driver_v2.py').read_text(encoding='utf8')
    assert sha((HERE/'evidence/request_audit_driver_v2.py').read_bytes())=='23a8a4de999ee21a6ff9c25e37b0a803167b48b22c5efbd08141f8207405e41a'
    anchor="assert previous.name=='codex-bfs-paper-20261114-s01-wordclients-06'"
    assert driver.count(anchor)==1
    driver=driver.replace(anchor,'assert previous.name=='+repr(cache_folder))
    end=driver.index('    names=[n for module in manifest[')
    footer=driver[driver.index("\n\nif __name__") :]
    driver=driver[:end]+'''    progress['stage']='diagnostic_compilation_complete';write('progress.json',progress)
    write('diagnostic.json',dict(status='compile_only_no_acceptance',modules=compiled,reused=reused,
        source_sha256={m:e['sha256'] for m,e in manifest['sources'].items()},
        source_manifest_sha256=sha((ROOT/'input.zip').read_bytes()),
        driver_sha256=sha(Path(__file__).read_bytes()),resource_properties=props,
        full_type_axiom_kernel_audit_performed=False,whole_paper_verified=False))
    write('failure.json',dict(stage='acceptance_not_run',module='full_audit_required',exit_code=0,failed_modules=[],
        diagnostics='Diagnostic compilation passed. Exact-type/axiom/fresh-kernel acceptance was not run. No acceptance credit.'))
'''+footer
    out=HERE/'evidence'/f"{profile['card']}_{args.attempt:02d}"
    assert out.is_dir() and not (out/'launch.json').exists()
    run_date="20261117" if profile['card'] in {"registrationbatch","initialsearch","initialdiscovery"} else "20261116"
    folder=f"/home/morse/codex-bfs-paper-{run_date}-s04-{profile['card']}-{args.attempt:02d}"
    unit=Path(folder).name+'.service'
    preflight=remote_audit.remote('''from pathlib import Path
import json,subprocess
p=Path(FOLDER);assert p.parent==Path.home() and not p.exists()
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split()),s
available=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
assert available>=12000000000
p.mkdir(mode=0o700)
print(json.dumps(dict(folder=str(p),available_memory_bytes=available)))
'''.replace('FOLDER',repr(folder)))
    archive=ROOT/'tmp'/f"bfs-paper-s01-{profile['card']}-{args.attempt:02d}.zip"
    assert not archive.exists()
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in manifest['sources'].items():
            data=(HERE/item['path']).read_bytes()
            assert sha(data)==item['sha256']
            z.writestr('source/'+module+'.lean',data)
    local_driver=ROOT/'tmp'/f"bfs-{profile['card']}-diagnostic-{args.attempt:02d}.py"
    local_driver.write_bytes(driver.encode())
    for source,name in [(archive,'input.zip'),(local_driver,'audit_driver.py')]:
        subprocess.run(['scp',*remote_audit.OPTS,str(source),remote_audit.HOST+':'+folder+'/'+name],check=True,timeout=60)
    launch=remote_audit.remote('''import json,subprocess
folder=FOLDER;unit=UNIT
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split())
cmd=['systemd-run','--user','--unit='+unit]
for p in ['MemoryMax=8000000000','MemorySwapMax=0','TasksMax=512','MemoryAccounting=yes','KillMode=control-group','OOMPolicy=kill','RuntimeMaxSec=3600','WorkingDirectory='+folder,'StandardOutput=append:'+folder+'/service.log','StandardError=append:'+folder+'/service.log']:cmd.append('--property='+p)
subprocess.run(cmd+['/usr/bin/python3',folder+'/audit_driver.py'],check=True,capture_output=True)
print(json.dumps(dict(launched=True,unit=unit)))
'''.replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
    record=dict(**launch,host=remote_audit.HOST,folder=folder,preflight=preflight,input_sha256=sha(archive.read_bytes()),
        driver_sha256=sha(local_driver.read_bytes()),development_only=True,acceptance_credit=False,
        dependency_receipt='bfs/formal/paper/'+dependency,dependency_receipt_sha256=sha((HERE/dependency).read_bytes()))
    (out/'sources.json').write_bytes((json.dumps(manifest,indent=2)+'\n').encode())
    (out/'launch.json').write_bytes((json.dumps(record,indent=2)+'\n').encode())
    print(json.dumps(record))

if __name__=='__main__':
    main()
