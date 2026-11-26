"""Source-bound whole-component diagnostic; NEVER a proof acceptance route."""
from pathlib import Path
import hashlib,json,os,re,shlex,subprocess,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import check_reviewed_attempt
from remote_audit import HOST,OPTS,remote
sha=lambda b:hashlib.sha256(b).hexdigest()

DRIVER=r'''from pathlib import Path
import hashlib,json,os,subprocess,zipfile
root=Path(__file__).resolve().parent
old=Path(OLD)
sha=lambda b:hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(root/'input.zip') as z:
    manifest=json.loads(z.read('sources.json'))
    for module,item in manifest['sources'].items():
        assert sha(z.read('source/'+module+'.lean'))==item['sha256']
        if module not in NEW:
            assert sha((old/'build'/(module+'.lean')).read_bytes())==item['sha256']
            for suffix in ['.olean','.olean.private','.olean.server']:
                assert (old/'build'/(module+suffix)).is_file()
    build=root/'build';build.mkdir()
    (build/'Diagnostic.lean').write_bytes(z.read('Diagnostic.lean'))
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean'
env=dict(os.environ,LEAN_PATH=str(old/'build'))
version=subprocess.check_output([str(lean),'--version'],env=env,text=True).strip()
cmd=[str(lean),'--memory=7168','-j1','-DwarningAsError=true','-o','Diagnostic.olean','Diagnostic.lean']
with (root/'compile_Diagnostic.log').open('w') as log:
    done=subprocess.run(cmd,cwd=build,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=1200)
report=dict(stage='diagnostic_only',exit_code=done.returncode,diagnostic_compiled=done.returncode==0,
    failed_modules=['compile_Diagnostic'],theorem_acceptance=False,fresh_imported_kernel=False,
    lean_version=version,source_sha256=manifest['sources'],diagnostic_sha256=sha((build/'Diagnostic.lean').read_bytes()),
    note='Development diagnostic uses the owned sixth-attempt cache. This is not accepted evidence; the original-module request-v2 audit is mandatory.')
(root/'failure.json').write_text(json.dumps(report,indent=2)+'\n')
(root/'progress.json').write_text(json.dumps(dict(stage='diagnostic_finished',current_module='Diagnostic'))+'\n')
raise SystemExit(done.returncode)
'''

def main():
    require_memory_budget(history=False)
    check_reviewed_attempt('suffixmean',7)
    out=HERE/'evidence/suffixmean_07'
    assert not (out/'launch.json').exists()
    profile=json.loads((HERE/'SUFFIX_MEAN_PROFILE.json').read_bytes())
    manifest=json.loads((HERE/'SUFFIX_MEAN_SOURCES.json').read_bytes())
    new=profile['new_modules']
    imports=set();pieces=[];origins=[]
    for module in new:
        data=(HERE/(module+'.lean')).read_bytes()
        assert sha(data)==manifest['sources'][module]['sha256']
        body=[];removed=[]
        for number,line in enumerate(data.decode().splitlines(keepends=True),1):
            match=re.fullmatch(r'public import ([A-Za-z0-9_.]+)\s*',line)
            if line.strip() in {'module','@[expose] public section'} or match:
                removed.append(dict(line=number,text=line.rstrip()))
                if match and match[1] not in new:imports.add(match[1])
            else:body.append(line)
        pieces.append(''.join(body))
        origins.append(dict(module=module,source_sha256=sha(data),removed_header_lines=removed))
    text='module\n'+''.join('public import '+m+'\n' for m in sorted(imports))+'\n@[expose] public section\n'+''.join(pieces)
    assert len(text.splitlines())<9000
    out.mkdir(exist_ok=True)
    (out/'Diagnostic.lean').write_bytes(text.encode())
    (out/'diagnostic_origins.json').write_text(json.dumps(dict(original_modules=origins,diagnostic_sha256=sha(text.encode()),original_bodies_unchanged=True,acceptance=False),indent=2)+'\n')
    previous=json.loads((HERE/'evidence/suffixmean_06/launch.json').read_bytes())
    folder='/home/morse/codex-bfs-paper-20261116-s04-suffixmean-07'
    unit=Path(folder).name+'.service'
    preflight=remote("""from pathlib import Path
import subprocess,json
p=Path(FOLDER)
assert p.parent==Path.home() and not p.exists()
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split())
available=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
assert available>=12000000000
p.mkdir(mode=0o700)
print(json.dumps(dict(folder=str(p),available_memory_bytes=available)))
""".replace('FOLDER',repr(folder)))
    archive=ROOT/'tmp/bfs-paper-s01-suffixmean-07.zip'
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        z.writestr('Diagnostic.lean',text)
        for module,item in manifest['sources'].items():
            data=(HERE/item['path']).read_bytes();assert sha(data)==item['sha256']
            z.writestr('source/'+module+'.lean',data)
    driver=ROOT/'tmp/bfs-suffix-diagnostic-driver.py'
    driver.write_text(DRIVER.replace('OLD',repr(previous['folder'])).replace('NEW',repr(new)),encoding='utf8')
    for path,name in [(archive,'input.zip'),(driver,'diagnostic_driver.py')]:
        subprocess.run(['scp',*OPTS,str(path),HOST+':'+folder+'/'+name],check=True,timeout=60)
    launched=remote("""import subprocess,json
folder=FOLDER;unit=UNIT
s=subprocess.check_output(['systemctl','--user','list-units','--type=service','--state=running','--no-legend','--plain'],text=True)
assert not any(l.split()[0].startswith('codex-') for l in s.splitlines() if l.split())
cmd=['systemd-run','--user','--unit='+unit]
for p in ['MemoryMax=8000000000','MemorySwapMax=0','TasksMax=512','MemoryAccounting=yes','KillMode=control-group','OOMPolicy=kill','RuntimeMaxSec=1800','WorkingDirectory='+folder,'StandardOutput=append:'+folder+'/service.log','StandardError=append:'+folder+'/service.log']:cmd.append('--property='+p)
subprocess.run(cmd+['/usr/bin/python3',folder+'/diagnostic_driver.py'],check=True,capture_output=True)
print(json.dumps(dict(launched=True,unit=unit)))
""".replace('FOLDER',repr(folder)).replace('UNIT',repr(unit)))
    record=dict(**launched,host=HOST,folder=folder,preflight=preflight,input_sha256=sha(archive.read_bytes()),
        driver_sha256=sha(driver.read_bytes()),diagnostic_only=True,theorem_acceptance=False,
        diagnostic_sha256=sha(text.encode()),cumulative_submission=7)
    (out/'launch.json').write_text(json.dumps(record,indent=2)+'\n')
    (out/'sources.json').write_text(json.dumps(manifest,indent=2)+'\n')
    driver.unlink()
    print(json.dumps(record))

if __name__=='__main__':main()
