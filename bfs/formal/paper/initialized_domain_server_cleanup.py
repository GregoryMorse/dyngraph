"""Retire only derived objects in terminal, owned initialized-domain diagnostics.

Original input archives, every Lean source and logs remain on the server;
all progressed source bytes and final evidence have already been retrieved.
The accepted canonical cache and every other research workspace are untouched.
"""
from pathlib import Path
import hashlib,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from remote_audit import remote

def main():
    require_memory_budget(history=False)
    accepted=json.loads((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes())
    assert accepted['complete_initialized_finite_word_domains_proved']
    receipt=HERE/'INITIALIZED_DOMAIN_SERVER_CLEANUP.json';assert not receipt.exists()
    owned=[]
    for n in range(1,3):
        folder=HERE/f'evidence/initializeddomain_{n:02d}'
        launch=json.loads((folder/'launch.json').read_bytes())
        observed=json.loads((folder/'observation.json').read_bytes())
        assert observed['unit']['MainPID']=='0'
        assert hashlib.sha256((folder/'sources.zip').read_bytes()).hexdigest()==launch['input_sha256']
        owned.append(dict(folder=launch['folder'],input_sha256=launch['input_sha256']))
    result=remote('''from pathlib import Path
import hashlib,json,subprocess,zipfile
sha=lambda data:hashlib.sha256(data).hexdigest()
home=Path.home().resolve();owned=OWNED
plans=[]
for n,item in enumerate(owned,1):
    folder=Path(item['folder'])
    assert folder==home/f'codex-bfs-paper-20261117-s04-initializeddomain-{n:02d}'
    assert not folder.is_symlink() and folder.resolve().parent==home
    status=dict(l.split('=',1) for l in subprocess.check_output(['systemctl','--user','show',folder.name+'.service','--property=MainPID','--property=ActiveState'],text=True).splitlines())
    assert status['MainPID']=='0' and status['ActiveState'] in ('inactive','failed')
    assert sha((folder/'input.zip').read_bytes())==item['input_sha256']
    build=folder/'build';assert not build.is_symlink() and build.resolve().parent==folder.resolve()
    with zipfile.ZipFile(folder/'input.zip') as z:
        manifest=json.loads(z.read('sources.json'))
        for module,entry in manifest['sources'].items():
            source=build/(module+'.lean')
            assert not source.is_symlink() and sha(source.read_bytes())==entry['sha256']
    objects=[]
    for path in build.iterdir():
        if path.name.endswith(('.olean','.olean.private','.olean.server','.ilean')):
            assert path.is_file() and not path.is_symlink() and path.resolve().parent==build.resolve()
            objects.append((path,path.stat().st_size))
    plans.append((folder,item,len(manifest['sources']),objects))
reports=[]
for folder,item,sources,objects in plans:
    assert not (folder/'retired_objects.json').exists()
    for path,size in objects:
        assert path.stat().st_size==size
        path.unlink()
    report=dict(folder=str(folder),input_sha256=item['input_sha256'],source_files_preserved=sources,
        derived_files_removed=len(objects),derived_bytes_removed=sum(size for _,size in objects),
        inputs_sources_and_logs_preserved=True)
    (folder/'retired_objects.json').write_text(json.dumps(report,indent=2)+'\\n')
    reports.append(report)
print(json.dumps(dict(status='terminal_owned_diagnostic_objects_retired',reports=reports,
    derived_bytes_removed=sum(r['derived_bytes_removed'] for r in reports),
    accepted_canonical_cache_preserved=True,other_research_workspaces_untouched=True)))
'''.replace('OWNED',repr(owned)))
    receipt.write_bytes((json.dumps(result,indent=2)+'\n').encode())
    print(json.dumps({k:result[k] for k in ['status','derived_bytes_removed','accepted_canonical_cache_preserved']}))

if __name__=='__main__':main()
