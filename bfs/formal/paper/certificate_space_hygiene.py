"""BFS-only source/privacy/cap/recovery checks for resident and dictionary space."""
from pathlib import Path
import hashlib,io,json,os,subprocess,sys,zipfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from evidence_storage import activate_history
from round_hygiene import privacy,raw_read,check_git_sources
from math_round import verify_accepted_record
sha=lambda d:hashlib.sha256(d).hexdigest()
def read(p):return json.loads(raw_read(p))
def write(p,v):p.write_bytes((json.dumps(v,indent=2)+'\n').encode())
def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT)
def physical():return sorted(Path(base)/n for base,_,names in os.walk(ROOT/'bfs',followlinks=False) for n in names)
def main():
    require_memory_budget(history=False);mode=sys.argv[1]
    history=activate_history()
    try:accepted=verify_accepted_record(HERE/'CERTIFICATE_SPACE_ACCEPTED.json')
    finally:history.close()
    out=(ROOT/accepted['result_path']).parent
    profile=dict(card='certificatespacefinal',prefix='CERTIFICATE_SPACE',accepted_record='CERTIFICATE_SPACE_ACCEPTED.json',
      expected_modules=701,expected_declarations=3436,new_declarations=21)
    if mode in ['staged','postcommit']:check_git_sources(out,profile,mode);return
    if mode in ['workspace','final']:
        source=(ROOT/'tmp/bfs-paper-s01-certificatespacefinal-06.zip').read_bytes()
        assert sha(source)==read(out/'launch.json')['input_sha256']
        assert not (out/'sources.zip').exists() or (out/'sources.zip').read_bytes()==source
        (out/'sources.zip').write_bytes(source)
        recoveries=[]
        for n in range(1,7):
            folder=HERE/f'evidence/certificatespace_{n:02d}';data=raw_read(folder/'sources.zip')
            assert sha(data)==read(folder/'launch.json')['input_sha256']
            assert read(folder/'observation.json')['unit']['MainPID']=='0'
            with zipfile.ZipFile(io.BytesIO(data)) as z:
                manifest=json.loads(z.read('sources.json'));assert manifest==read(folder/'sources.json')
                assert set(z.namelist())=={'sources.json'}|{'source/'+m+'.lean' for m in manifest['sources']}
                for m,item in manifest['sources'].items():
                    data=z.read('source/'+m+'.lean');assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
            recoveries.append(dict(attempt=n,input_sha256=read(folder/'launch.json')['input_sha256'],source_bytes_verified=True))
        inventory=[];archives=[]
        parent=read(HERE/'evidence/certificatepeakfinal_09/final_workspace_checks.json')
        previous={a['path']:a for a in parent['archives']}
        for p in physical():
            rel=p.relative_to(ROOT).as_posix()
            assert p.suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'},rel
            if p.suffix.lower()=='.lean':
                data=p.read_bytes();count=len(data.splitlines());assert count<=10000,(rel,count)
                inventory.append(dict(path=rel,lines=count,sha256=sha(data)))
            if p.suffix.lower()=='.zip':
                digest=sha(p.read_bytes())
                if rel in previous and previous[rel]['sha256']==digest:archives.append(previous[rel]);continue
                count=0
                with zipfile.ZipFile(p) as z:
                    for item in z.infolist():
                        assert Path(item.filename).suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
                        if item.filename.lower().endswith('.lean'):
                            assert len(z.read(item).splitlines())<=10000;count+=1
                archives.append(dict(path=rel,sha256=digest,lean_members=count))
        originals=parent['private_originals_preserved']
        for p,digest in originals.items():assert sha((ROOT/p).read_bytes())==digest
        # Recovering retired archives lazily reopens the Git reader. Close it
        # before ordinary Git subprocesses, preserving the shared child quota.
        history.close()
        ledger=read(ROOT/'bfs/COMPLETION_LEDGER.json');old=json.loads(git('show','HEAD:bfs/COMPLETION_LEDGER.json'))
        assert ledger['counts']==old['counts'] and ledger['major_obligation_closures']==old['major_obligation_closures']
        assert git('show','HEAD:bfs/formal/paper/claim_closures.json')==(HERE/'claim_closures.json').read_bytes()
        assert {x['id']:x['required_conclusion'] for x in old['delivery_obligations']}=={x['id']:x['required_conclusion'] for x in ledger['delivery_obligations']}
        report,bfs,other=privacy()
        result=dict(status='passed',scope='BFS only; resident certificate/dictionary-space component, not full space or whole paper',
          accepted_evidence_sha256=sha((HERE/'CERTIFICATE_SPACE_ACCEPTED.json').read_bytes()),
          physical_lean_files=len(inventory),largest_physical_lean=max(inventory,key=lambda x:x['lines']),line_cap=10000,
          all_physical_Lean_and_archive_members_within_10000_lines=True,archives=archives,attempt_source_recovery=recoveries,
          all_original_theorem_statements_and_algorithm_definitions_preserved=True,
          private_originals_preserved=originals,bfs_privacy_findings=bfs,other_project_privacy_findings=other,committed_path_guard=report,
          major_obligations_completed=4,registered_mathematical_claims=12,new_major_closures=0,new_claim_closures=0,
          simultaneous_model_space_proved=False,whole_paper_verified=False,whole_monorepo_ready=False,
          physical_enumeration='Native os.walk; retired Git evidence is verified separately.')
        write(out/('workspace_checks.json' if mode=='workspace' else 'final_workspace_checks.json'),result)
        print(json.dumps({k:result[k] for k in ['status','physical_lean_files','largest_physical_lean','bfs_privacy_findings','other_project_privacy_findings']}));return
    if mode=='history-plan':
        from archive_history import protected
        folders=[HERE/f'evidence/certificatespace_{n:02d}' for n in range(2,6)]
        listing=git('ls-tree','-r','-z','HEAD','--',*[p.relative_to(ROOT).as_posix() for p in folders]);blobs={}
        for row in listing.split(b'\0'):
            if row:
                head,p=row.split(b'\t',1);_,kind,oid=head.decode().split();assert kind=='blob'
                blobs[p.decode()]=oid
        files={}
        for folder in folders:
            assert read(folder/'observation.json')['unit']['MainPID']=='0'
            for p in folder.iterdir():
                if p.suffix=='.lean':continue
                protected(p);assert p.is_file() and p.suffix in {'.json','.log','.zip'}
                rel=p.relative_to(ROOT).as_posix();data=p.read_bytes()
                files[rel]=dict(git_blob=blobs[rel],size=len(data),sha256=sha(data))
        assert set(files)=={p for p in blobs if not p.endswith('.lean')}
        keep={p for p in physical() if p.suffix=='.lean'}
        keep|={out/n for n in ['sources.zip','sources.json','result.json','workspace_checks.json']}
        keep|={HERE/f'evidence/certificatespace_{i:02d}'/n for i in [1,6] for n in ['sources.zip','sources.json']}
        retained={p.relative_to(ROOT).as_posix():dict(size=p.stat().st_size,sha256=sha(p.read_bytes())) for p in sorted(keep)}
        record=dict(schema_version=1,repository_root='.',created_date='2026-11-17',
          scope='Terminal resident-space diagnostics 02-05 non-Lean files only. Every physical Lean/draft, first/latest/final freeze, private original and accepted evidence remains.',
          recovery_commit=git('rev-parse','HEAD').decode().strip(),recovery_tag=None,files=files,retained_worktree=retained,
          before=dict(files=len(physical()),bytes=sum(p.stat().st_size for p in physical())),
          archive=dict(files=len(files),bytes=sum(x['size'] for x in files.values())),proof_goal_resumed=False,verification_claims_changed=False,git_history_rewritten=False)
        target=HERE.parent/'history/segments/certificatespace-06.index.json';assert not target.exists();write(target,record)
        print(json.dumps(dict(index=target.relative_to(ROOT).as_posix(),files=len(files),bytes=record['archive']['bytes'])));return
    assert mode=='recovery'
    for n in range(2,6):assert sha(raw_read(HERE/f'evidence/certificatespace_{n:02d}/sources.zip'))==read(HERE/f'evidence/certificatespace_{n:02d}/launch.json')['input_sha256']
    result=dict(status='passed',all_four_retired_inputs_recovered_and_hash_verified=True,accepted_receipt_revalidated=True,
      index_sha256=sha((HERE.parent/'history/segments/certificatespace-06.index.json').read_bytes()),
      accepted_receipt_sha256=sha((HERE/'CERTIFICATE_SPACE_ACCEPTED.json').read_bytes()),old_receipts_relabelled=False)
    write(out/'history_recovery_checks.json',result);print(json.dumps(result))
if __name__=='__main__':main()
