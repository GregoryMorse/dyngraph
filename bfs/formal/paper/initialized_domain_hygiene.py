"""BFS-only source, privacy, size and recoverability checks for initialized domains.

The canonical Lean receipt supplies proof acceptance. These storage checks
never relabel an old receipt or modify another project's files.
"""
from pathlib import Path
import hashlib,json,subprocess,sys,zipfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from math_round import verify_accepted_record
from round_hygiene import privacy,raw_read

def sha(data):return hashlib.sha256(data).hexdigest()
def read(path):return json.loads(raw_read(path))
def write(path,value):path.write_bytes((json.dumps(value,indent=2)+'\n').encode())
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT)

def main():
    require_memory_budget(history=False)
    mode=sys.argv[1]
    history=None
    if not (HERE/'evidence/initializeddomain_02/sources.zip').is_file():
        from evidence_storage import activate_history
        history=activate_history()
    accepted=verify_accepted_record(HERE/'INITIALIZED_DOMAIN_ACCEPTED.json')
    if history is not None:history.close()
    out=ROOT/accepted['result_path'];out=out.parent
    manifest=read(ROOT/accepted['sources_path'])
    if mode=='workspace':
        archive=ROOT/'tmp/bfs-paper-s01-initializeddomainfinal-02.zip'
        data=archive.read_bytes()
        assert sha(data)==read(out/'launch.json')['input_sha256']
        assert not (out/'sources.zip').exists() or (out/'sources.zip').read_bytes()==data
        (out/'sources.zip').write_bytes(data)
        recoveries=[]
        for n in range(1,3):
            folder=HERE/f'evidence/initializeddomain_{n:02d}'
            raw=raw_read(folder/'sources.zip');launch=read(folder/'launch.json')
            assert sha(raw)==launch['input_sha256']
            assert read(folder/'observation.json')['unit']['MainPID']=='0'
            import io
            with zipfile.ZipFile(io.BytesIO(raw)) as z:
                frozen=json.loads(z.read('sources.json'))
                assert frozen==read(folder/'sources.json')
                assert set(z.namelist())=={'sources.json'}|{'source/'+m+'.lean' for m in frozen['sources']}
                for module,item in frozen['sources'].items():
                    source=z.read('source/'+module+'.lean')
                    assert sha(source)==item['sha256'] and len(source.splitlines())<=10000
            recoveries.append(dict(attempt=n,input_sha256=sha(raw),all_source_bytes_verified=True))
        parent=read(HERE/'evidence/globaldomainfinal_09/workspace_checks.json')
        prior={x['path']:x for x in parent['archives']}
        inventory=[];archives=[]
        for path in sorted((ROOT/'bfs').rglob('*')):
            if not path.is_file():continue
            relative=path.relative_to(ROOT).as_posix()
            assert path.suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'},relative
            if path.suffix.lower()=='.lean':
                source=path.read_bytes();lines=len(source.splitlines());assert lines<=10000,(relative,lines)
                inventory.append(dict(path=relative,lines=lines,sha256=sha(source)))
            if path.suffix.lower()=='.zip':
                data=path.read_bytes();digest=sha(data)
                if relative in prior and prior[relative]['sha256']==digest:
                    archives.append(prior[relative]);continue
                largest=None;count=0
                with zipfile.ZipFile(path) as z:
                    for info in z.infolist():
                        assert Path(info.filename).suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
                        if info.filename.lower().endswith('.lean'):
                            lines=len(z.read(info).splitlines());assert lines<=10000
                            count+=1
                            if largest is None or lines>largest['lines']:largest=dict(member=info.filename,lines=lines)
                archives.append(dict(path=relative,sha256=digest,lean_members=count,largest_lean=largest))
        originals={
          'bfs_paper/dynlexbfs.tex':'b6eab086038af6a365b3e9ca42dc5c5f60078430d8099569cf15ce202fcbd70c',
          'bfs_paper/private_history/initialized_domains_2026-11-17/dynlexbfs_before.tex':'fff72f49c0e2913793a1c4c93c4545a240e35dd8ca13884a35220b80fe579e4b',
          'bfs_paper/private_history/raw_history_probability_2026-11-17/dynlexbfs_before.tex':'0bd82be778723ebe5c79a89c0a141cf770127e6a584a5fe019107a3f88cc5163',
          'bfs_paper/private_history/interface_correction_2026-11-13/dynlexbfs_before.tex':'3800b6331545cd177a2b5c9cb43f46d626c0abe3da10022550df6758104676fd'}
        assert all(sha((ROOT/p).read_bytes())==h for p,h in originals.items())
        assert (HERE/'claim_closures.json').read_bytes()==git('show','HEAD:bfs/formal/paper/claim_closures.json')
        old=json.loads(git('show','HEAD:bfs/COMPLETION_LEDGER.json'));current=read(ROOT/'bfs/COMPLETION_LEDGER.json')
        for key in ['counts','paper_claims','delivery_obligations','major_obligation_closures']:assert old[key]==current[key]
        report,bfs,other=privacy()
        result=dict(status='passed',scope='BFS only',accepted_evidence_sha256=sha((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes()),
            physical_lean_files=len(inventory),largest_physical_lean=max(inventory,key=lambda x:x['lines']),
            physical_source_inventory_sha256=sha(json.dumps(inventory,sort_keys=True).encode()),line_cap=10000,oversized_lean_files=[],
            archives=archives,attempt_source_recovery=recoveries,bfs_privacy_findings=bfs,other_project_privacy_findings=other,
            committed_path_guard=report,private_originals_preserved=originals,whole_claim_registry_and_major_counts_unchanged=True,
            all_physical_Lean_and_drafts_preserved=True,whole_monorepo_ready=False)
        write(out/'workspace_checks.json',result)
        print(json.dumps({k:result[k] for k in ['status','physical_lean_files','largest_physical_lean','bfs_privacy_findings','other_project_privacy_findings']}));return
    assert mode in ('staged','postcommit')
    from round_hygiene import check_git_sources
    check_git_sources(out,dict(card='initializeddomainfinal',prefix='INITIALIZED_DOMAIN',accepted_record='INITIALIZED_DOMAIN_ACCEPTED.json',expected_modules=680,expected_declarations=3353,new_declarations=11),mode)

if __name__=='__main__':main()
