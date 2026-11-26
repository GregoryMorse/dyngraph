"""BFS-only source, privacy, size and recoverability checks for time clauses.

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
    if not (HERE/'evidence/timeclauses_02/sources.zip').is_file():
        from evidence_storage import activate_history
        history=activate_history()
    accepted=verify_accepted_record(HERE/'TIME_CLAUSES_ACCEPTED.json')
    if history is not None:history.close()
    out=ROOT/accepted['result_path'];out=out.parent
    manifest=read(ROOT/accepted['sources_path'])
    if mode=='workspace':
        archive=ROOT/'tmp/bfs-paper-s01-timeclausesfinal-08.zip'
        data=archive.read_bytes()
        assert sha(data)==read(out/'launch.json')['input_sha256']
        assert not (out/'sources.zip').exists() or (out/'sources.zip').read_bytes()==data
        (out/'sources.zip').write_bytes(data)
        recoveries=[]
        for n in range(1,9):
            folder=HERE/f'evidence/timeclauses_{n:02d}'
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
        parent=read(HERE/'evidence/initializeddomainfinal_02/workspace_checks.json')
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
        paper=read(HERE/'TIME_CLAUSES_MANUSCRIPT.json')
        originals={
          'bfs_paper/dynlexbfs.tex':paper['current_sha256'],
          'bfs_paper/private_history/time_clauses_2026-11-17/dynlexbfs_before.tex':'b6eab086038af6a365b3e9ca42dc5c5f60078430d8099569cf15ce202fcbd70c',
          'bfs_paper/private_history/time_clauses_2026-11-17/dynlexbfs_phases_draft.tex':'ecbcd83c9cd54cd7b228d264d1598ed281bc0398462bbedf88d8b561b013987f',
          'bfs_paper/private_history/initialized_domains_2026-11-17/dynlexbfs_before.tex':'fff72f49c0e2913793a1c4c93c4545a240e35dd8ca13884a35220b80fe579e4b',
          'bfs_paper/private_history/raw_history_probability_2026-11-17/dynlexbfs_before.tex':'0bd82be778723ebe5c79a89c0a141cf770127e6a584a5fe019107a3f88cc5163',
          'bfs_paper/private_history/interface_correction_2026-11-13/dynlexbfs_before.tex':'3800b6331545cd177a2b5c9cb43f46d626c0abe3da10022550df6758104676fd'}
        assert all(sha((ROOT/p).read_bytes())==h for p,h in originals.items())
        previousClaims=json.loads(git('show','HEAD:bfs/formal/paper/claim_closures.json'))['claims']
        claims=read(HERE/'claim_closures.json')['claims']
        closed={'LEX:complexity:'+suffix for suffix in ['active','inert','blocks','global','probability']}
        assert claims[:-5]==previousClaims and {c['id'] for c in claims[-5:]}==closed
        old=json.loads(git('show','HEAD:bfs/COMPLETION_LEDGER.json'));current=read(ROOT/'bfs/COMPLETION_LEDGER.json')
        for before,after in zip(old['paper_claims'],current['paper_claims'],strict=True):
            if before['id'] not in closed:assert before==after
            else:
                assert all(before[k]==after[k] for k in before if k not in {'mathematical_claim_complete','paper_scope_status','mathematical_closure_evidence'})
                assert after['mathematical_claim_complete'] and after['mathematical_closure_evidence']==[next(c for c in claims if c['id']==after['id'])]
        assert old['major_obligation_closures']==current['major_obligation_closures'][:-1]
        assert current['major_obligation_closures'][-1]['id']=='S04.expectation'
        counts=dict(old['counts']);counts['completed_major_mathematical_obligations']=4;counts['newly_proved_claims']=12
        assert current['counts']==counts
        assert {x['id']:x['required_conclusion'] for x in old['delivery_obligations']}=={x['id']:x['required_conclusion'] for x in current['delivery_obligations']}
        report,bfs,other=privacy()
        result=dict(status='passed',scope='BFS only',accepted_evidence_sha256=sha((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes()),
            physical_lean_files=len(inventory),largest_physical_lean=max(inventory,key=lambda x:x['lines']),
            physical_source_inventory_sha256=sha(json.dumps(inventory,sort_keys=True).encode()),line_cap=10000,oversized_lean_files=[],
            archives=archives,attempt_source_recovery=recoveries,bfs_privacy_findings=bfs,other_project_privacy_findings=other,
            committed_path_guard=report,private_originals_preserved=originals,old_claim_registry_entries_unchanged=True,new_mathematical_claim_closures=5,major_obligations_completed=4,only_new_major_closure="S04.expectation",
            all_physical_Lean_and_drafts_preserved=True,whole_monorepo_ready=False)
        write(out/'workspace_checks.json',result)
        print(json.dumps({k:result[k] for k in ['status','physical_lean_files','largest_physical_lean','bfs_privacy_findings','other_project_privacy_findings']}));return
    if mode=='history-plan':
        from archive_history import protected
        files={};folders=[HERE/f'evidence/timeclauses_{n:02d}' for n in range(2,8)]
        listing=git('ls-tree','-r','-z','HEAD','--',*[p.relative_to(ROOT).as_posix() for p in folders])
        blobs={r.split(b'\t',1)[1].decode():r.split(b'\t',1)[0].split()[2].decode() for r in listing.split(b'\0') if r}
        for folder in folders:
            assert read(folder/'observation.json')['unit']['MainPID']=='0'
            for path in folder.iterdir():
                if path.suffix=='.lean':continue
                protected(path);assert path.is_file() and path.suffix in {'.json','.log','.zip'}
                relative=path.relative_to(ROOT).as_posix();data=path.read_bytes()
                files[relative]=dict(git_blob=blobs[relative],size=len(data),sha256=sha(data))
        assert set(files)=={p for p in blobs if not p.endswith('.lean')}
        keep={p for p in (ROOT/'bfs').rglob('*.lean') if p.is_file()}
        keep|={out/n for n in ['sources.zip','sources.json','result.json','workspace_checks.json']}
        keep|={HERE/'evidence/timeclauses_01'/n for n in ['sources.zip','sources.json']}
        keep|={HERE/'evidence/timeclauses_08'/n for n in ['sources.zip','sources.json']}
        retained={p.relative_to(ROOT).as_posix():dict(size=p.stat().st_size,sha256=sha(p.read_bytes())) for p in sorted(keep)}
        record=dict(schema_version=1,repository_root='.',created_date='2026-11-17',
            scope='Terminal raw-history middle diagnostics 02-07 only. Every physical Lean source/draft, first and final freezes, private originals and final accepted evidence remain. No verification claim changes.',
            recovery_commit=git('rev-parse','HEAD').decode().strip(),recovery_tag=None,files=files,retained_worktree=retained,
            before=dict(files=sum(1 for p in (ROOT/'bfs').rglob('*') if p.is_file()),bytes=sum(p.stat().st_size for p in (ROOT/'bfs').rglob('*') if p.is_file())),
            archive=dict(files=len(files),bytes=sum(x['size'] for x in files.values())),proof_goal_resumed=False,verification_claims_changed=False,git_history_rewritten=False)
        path=HERE.parent/'history/segments/timeclauses-08.index.json';assert not path.exists();write(path,record)
        print(json.dumps(dict(index=path.relative_to(ROOT).as_posix(),files=len(files),bytes=record['archive']['bytes'])));return
    assert mode in ('staged','postcommit','recovery')
    if mode=='recovery':
        from evidence_storage import activate_history
        history=activate_history()
        try:
            verify_accepted_record(HERE/'TIME_CLAUSES_ACCEPTED.json')
            for n in range(2,8):assert sha(raw_read(HERE/f'evidence/timeclauses_{n:02d}/sources.zip'))==read(HERE/f'evidence/timeclauses_{n:02d}/launch.json')['input_sha256']
        finally:history.close()
        checks=dict(storage_recovery='passed',accepted_receipt_revalidated=True,
            accepted_receipt_sha256=sha((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes()),
            retired_source_inputs_verified=6,
            index_sha256=sha((HERE.parent/'history/segments/timeclauses-08.index.json').read_bytes()),
            private_sources_in_recovery_archives=False,old_receipts_relabelled=False,whole_monorepo_ready=False)
        write(out/'history_recovery_checks.json',checks)
        print(json.dumps(checks));return
    from round_hygiene import check_git_sources
    check_git_sources(out,dict(card='timeclausesfinal',prefix='TIME_CLAUSES',accepted_record='TIME_CLAUSES_ACCEPTED.json',expected_modules=685,expected_declarations=3374,new_declarations=21),mode)

if __name__=='__main__':main()
