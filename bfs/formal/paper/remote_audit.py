"""Operate one owned, bounded BFS paper audit on the authorized .111 host."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shlex
import subprocess
import sys
import zipfile

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import check_reviewed_attempt

HOST='157.181.172.111'
OPTS=['-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','-o','ConnectTimeout=12','-o','ForwardAgent=no']


def remote(code):
    result=subprocess.run(['ssh',*OPTS,HOST,'python3 -c '+shlex.quote(code)],
                          check=True,capture_output=True,text=True,timeout=60)
    return json.loads(result.stdout)


def main():
    require_memory_budget(history=False)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mode',choices=['launch','observe','retrieve'])
    ap.add_argument('--attempt',type=int,default=1)
    ap.add_argument('--card',choices=['core','pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry','allentryfinal','hashmean','linearresize','linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal'],default='core')
    ap.add_argument('--manifest',type=Path,help='Explicit frozen manifest for a mathematical subclosure.')
    ap.add_argument('--reuse-attempt',type=int)
    ap.add_argument('--reuse-card',choices=['core','pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry','allentryfinal','hashmean','linearresize','linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal'],default='core')
    args=ap.parse_args()
    check_reviewed_attempt(args.card,args.attempt)
    suffix=('' if args.card=='core' else args.card+'-')+f'{args.attempt:02d}'
    folder='/home/morse/codex-bfs-paper-'+('20261114' if args.card in ['verifier','recording','suffixclients','storedcomposition','activegraph','allentry','allentryfinal','hashmean','linearresize','linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal'] else '20261113')+'-s01-'+suffix
    if args.card in ['rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal']:folder=folder.replace('20261114','20261115')
    if args.card=='rowread':folder=folder.replace('20261115','20261116')
    if args.card=='treeclients':folder=folder.replace('20261114','20261116')
    if args.card=='treestate':folder='/home/morse/codex-bfs-paper-20261116-s01-treestate-'+f'{args.attempt:02d}'
    if args.card=='treeprepare':folder='/home/morse/codex-bfs-paper-20261116-s01-treeprepare-'+f'{args.attempt:02d}'
    if args.card=='treecontrol':folder='/home/morse/codex-bfs-paper-20261116-s01-treecontrol-'+f'{args.attempt:02d}'
    if args.card=='firsthitrow':folder='/home/morse/codex-bfs-paper-20261116-s01-firsthitrow-'+f'{args.attempt:02d}'
    if args.card=='firsthitjoin':folder='/home/morse/codex-bfs-paper-20261116-s01-firsthitjoin-'+f'{args.attempt:02d}'
    if args.card=='suffixmath':folder='/home/morse/codex-bfs-paper-20261116-s03-suffixmath-'+f'{args.attempt:02d}'
    if args.card=='activemath':folder='/home/morse/codex-bfs-paper-20261116-s03-activemath-'+f'{args.attempt:02d}'
    if args.card=='historymath':folder='/home/morse/codex-bfs-paper-20261116-s03-historymath-'+f'{args.attempt:02d}'
    if args.card=='suffixmean':folder='/home/morse/codex-bfs-paper-20261116-s04-suffixmean-'+f'{args.attempt:02d}'
    if args.card=='entrymean':folder='/home/morse/codex-bfs-paper-20261116-s04-entrymean-'+f'{args.attempt:02d}'
    if args.card=='headmean':folder='/home/morse/codex-bfs-paper-20261116-s04-headmean-'+f'{args.attempt:02d}'
    if args.card=='fringemean':folder='/home/morse/codex-bfs-paper-20261116-s04-fringemean-'+f'{args.attempt:02d}'
    if args.card=='leafmean':folder='/home/morse/codex-bfs-paper-20261116-s04-leafmean-'+f'{args.attempt:02d}'
    if args.card=='reclaimmean':folder='/home/morse/codex-bfs-paper-20261116-s04-reclaimmean-'+f'{args.attempt:02d}'
    if args.card=='preparemean':folder='/home/morse/codex-bfs-paper-20261116-s04-preparemean-'+f'{args.attempt:02d}'
    if args.card=='boundaryquery':folder='/home/morse/codex-bfs-paper-20261116-s04-boundaryquery-'+f'{args.attempt:02d}'
    if args.card=='boundaryrepair':folder='/home/morse/codex-bfs-paper-20261116-s04-boundaryrepair-'+f'{args.attempt:02d}'
    if args.card=='deferredmean':folder='/home/morse/codex-bfs-paper-20261116-s04-deferredmean-'+f'{args.attempt:02d}'
    if args.card=='storedmean':folder='/home/morse/codex-bfs-paper-20261116-s04-storedmean-'+f'{args.attempt:02d}'
    if args.card=='activejoin':folder='/home/morse/codex-bfs-paper-20261116-s04-activejoin-'+f'{args.attempt:02d}'
    if args.card=='cleanuptail':folder='/home/morse/codex-bfs-paper-20261116-s04-cleanuptail-'+f'{args.attempt:02d}'
    if args.card=='boundaryjoin':folder='/home/morse/codex-bfs-paper-20261116-s04-boundaryjoin-'+f'{args.attempt:02d}'
    if args.card=='cachejoin':folder='/home/morse/codex-bfs-paper-20261116-s04-cachejoin-'+f'{args.attempt:02d}'
    if args.card=='historytime':folder='/home/morse/codex-bfs-paper-20261116-s04-historytime-'+f'{args.attempt:02d}'
    if args.card=='registrationmean':folder='/home/morse/codex-bfs-paper-20261116-s04-registrationmean-'+f'{args.attempt:02d}'
    if args.card=='registrationbatch':folder='/home/morse/codex-bfs-paper-20261117-s04-registrationbatch-'+f'{args.attempt:02d}'
    if args.card=='initialsearch':folder='/home/morse/codex-bfs-paper-20261117-s04-initialsearch-'+f'{args.attempt:02d}'
    if args.card=='initialdiscovery':folder='/home/morse/codex-bfs-paper-20261117-s04-initialdiscovery-'+f'{args.attempt:02d}'
    if args.card=='initializerjoin':folder='/home/morse/codex-bfs-paper-20261117-s04-initializerjoin-'+f'{args.attempt:02d}'
    if args.card=='rawentryfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-rawentry-final-'+f'{args.attempt:02d}'
    if args.card=='rawhistoryfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-rawhistory-final-'+f'{args.attempt:02d}'
    if args.card=='globaldomainfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-globaldomain-final-'+f'{args.attempt:02d}'
    if args.card=='initializeddomainfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-initializeddomain-final-'+f'{args.attempt:02d}'
    if args.card=='timeclausesfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-timeclauses-final-'+f'{args.attempt:02d}'
    if args.card=='certificatepeakfinal':folder='/home/morse/codex-bfs-paper-20261117-s04-certificatepeak-final-'+f'{args.attempt:02d}'
    if args.card=='certificatespacefinal':folder='/home/morse/codex-bfs-paper-20261117-s04-certificatespace-final-'+f'{args.attempt:02d}'
    unit=Path(folder).name+'.service'
    out=HERE/'evidence'/f'{"attempt" if args.card=="core" else args.card}_{args.attempt:02d}'
    driver_path=HERE/('evidence/recording_audit_driver_v1.py' if args.card in ['recording','suffixclients','storedcomposition','activegraph','allentry','allentryfinal','hashmean','linearresize','linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal'] else 'audit_driver.py')
    if args.card in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal']:driver_path=HERE/'evidence/request_audit_driver_v2.py'
    if args.mode=='launch':
        if args.manifest is not None:
            assert args.card in {'suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal'} and args.manifest.resolve().is_relative_to(HERE)
        manifest=json.loads((args.manifest or HERE/'sources.json').read_text())
        if args.reuse_attempt is not None:
            assert 1<=args.reuse_attempt<=6
            assert args.reuse_card!=args.card or args.reuse_attempt<args.attempt
            previous=json.loads((HERE/'evidence'/f'{"attempt" if args.reuse_card=="core" else args.reuse_card}_{args.reuse_attempt:02d}'/'launch.json').read_text())
            manifest['reuse_fresh_dependencies']=dict(folder=previous['folder'],input_sha256=previous['input_sha256'])
            if args.card in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin','suffixmath','activemath','historymath','suffixmean','entrymean','headmean','fringemean','leafmean','reclaimmean','preparemean','boundaryquery','boundaryrepair','deferredmean','storedmean','activejoin','cleanuptail','boundaryjoin','cachejoin','historytime','registrationmean','registrationbatch','initialsearch','initialdiscovery','initializerjoin','callscratch','rawentryfinal','rawhistoryfinal','globaldomainfinal','initializeddomainfinal','timeclausesfinal','certificatepeakfinal','certificatespacefinal']:
                assert args.reuse_card=='wordclients' and args.reuse_attempt==6
                prior=HERE/'evidence/wordclients_06/result.json'
                manifest['reuse_fresh_dependencies']['result_sha256']=hashlib.sha256(prior.read_bytes()).hexdigest()
        assert not (out/'launch.json').exists()
        preflight=remote("""from pathlib import Path
import json,subprocess
p=Path(FOLDER)
assert p.parent==Path.home() and not p.exists()
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split()),s
available=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
assert available>=12000000000,available
assert (Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean').is_file()
p.mkdir(mode=0o700)
print(json.dumps(dict(available_memory_bytes=available,folder=str(p))))
""".replace('FOLDER',repr(folder)))
        archive=REPO/'tmp'/f'bfs-paper-s01-{args.card}-{args.attempt:02d}.zip'
        with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as z:
            z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
            for module,item in manifest['sources'].items():
                data=(HERE/item['path']).read_bytes()
                assert hashlib.sha256(data).hexdigest()==item['sha256']
                z.writestr('source/'+module+'.lean',data)
        for source,name in [(archive,'input.zip'),(driver_path,'audit_driver.py')]:
            subprocess.run(['scp',*OPTS,str(source),HOST+':'+folder+'/'+name],check=True,timeout=60)
        launched=remote("""import json,subprocess
folder=FOLDER;unit=UNIT
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split())
cmd=['systemd-run','--user','--unit='+unit]
for p in ['MemoryMax=8000000000','MemorySwapMax=0','TasksMax=512','MemoryAccounting=yes','KillMode=control-group','OOMPolicy=kill','RuntimeMaxSec=3600','WorkingDirectory='+folder,'StandardOutput=append:'+folder+'/service.log','StandardError=append:'+folder+'/service.log']:cmd.append('--property='+p)
subprocess.run(cmd+['/usr/bin/python3',folder+'/audit_driver.py'],check=True,capture_output=True)
print(json.dumps(dict(launched=True,unit=unit)))
""".replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
        out.mkdir(parents=True,exist_ok=True)
        record=dict(**launched,host=HOST,folder=folder,preflight=preflight,
                    input_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),
                    driver_sha256=hashlib.sha256(driver_path.read_bytes()).hexdigest())
        (out/'launch.json').write_text(json.dumps(record,indent=2)+'\n')
        (out/'sources.json').write_text(json.dumps(manifest,indent=2)+'\n')
        print(json.dumps(record));return
    state=remote("""from pathlib import Path
import json,subprocess
p=Path(FOLDER)
s=dict(l.split('=',1) for l in subprocess.check_output(['systemctl','--user','show',UNIT,'--property=MainPID','--property=ActiveState','--property=SubState','--property=MemoryMax','--property=MemorySwapMax','--property=MemoryPeak'],text=True).splitlines())
def read(n):return json.loads((p/n).read_text()) if (p/n).is_file() else None
print(json.dumps(dict(unit=s,progress=read('progress.json'),failure=read('failure.json'),result=read('result.json'))))
""".replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
    (out/'observation.json').write_text(json.dumps(state,indent=2)+'\n')
    if args.mode=='observe':
        progress=state['progress'] or {}
        print(json.dumps(dict(unit=state['unit'],stage=progress.get('stage'),
            compiled_modules=len(progress.get('compiled_modules',[])),current_module=progress.get('current_module'),
            failure=state['failure'],passed=bool(state['result']))));return
    assert state['unit']['MainPID']=='0' and state['unit']['ActiveState'] in ['inactive','failed']
    files=['service.log','progress.json']+(['result.json','PaperTypes.log','PaperAxioms.log','PaperTypes.lean','PaperAxioms.lean','PaperAudit.lean','kernel.log'] if state['result'] else ['failure.json'])
    if not state['result'] and state['failure']:
        for label in state['failure'].get('failed_modules',[]):
            assert re.fullmatch(r'compile_[A-Za-z0-9_]+',label)
            files.append(label+'.log')
    for name in files:
        subprocess.run(['scp',*OPTS,HOST+':'+folder+'/'+name,str(out/name)],check=True,timeout=60)
    if state['result']:
        result=json.loads((out/'result.json').read_text())
        frozen=json.loads((out/'sources.json').read_text())
        assert result['source_sha256']=={n:e['sha256'] for n,e in frozen['sources'].items()}
        assert result['driver_sha256']==json.loads((out/'launch.json').read_text())['driver_sha256']
        for label,key in [('PaperTypes.log','type_log_sha256'),('PaperAxioms.log','axiom_log_sha256')]:
            assert hashlib.sha256((out/label).read_bytes()).hexdigest()==result[key]
        assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in result['axioms'].values())
    print(json.dumps(dict(retrieved=True,passed=bool(state['result']),local_folder=str(out))))


if __name__=='__main__':
    main()
