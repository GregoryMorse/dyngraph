"""Retire only reviewed whole-space diagnostics; no proof acceptance implied."""
from pathlib import Path
from datetime import date
import hashlib,json,subprocess,sys
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from whole_space_round import diagnostic,read,write,physical,OUT,ATTEMPT
from whole_space_prepare import evidence_bytes
sha=lambda d:hashlib.sha256(d).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT)
def main():
    require_memory_budget(history=False);diagnostic();mode=sys.argv[1]
    assert ATTEMPT in [6,12,17,18,24,31,32,36,43,48,55,61,66,74,78,84]
    review_block={12:12,17:12,18:18,24:24,31:30,32:30,36:36,43:42,48:48,55:54,61:60,
      66:66,74:72,78:78,84:84}.get(ATTEMPT)
    review=read(HERE/('WHOLE_SPACE_STRATEGY_REVIEW.json' if ATTEMPT==6 else
      f'WHOLE_SPACE_STRATEGY_REVIEW_{review_block}.json'))
    if ATTEMPT==17:
        from whole_space_prepare import validate
        validate(18)
        assert review['reviewed_attempts']==list(range(7,13)) and review['next_attempts']==list(range(13,19))
    else:
        reviewed=review_block if review_block is not None else ATTEMPT
        assert review['reviewed_attempts']==list(range(reviewed-5,reviewed+1))
    if ATTEMPT in [18,24,31,32,36,43,48,55,61,66,74,78,84]:
        from whole_space_prepare import validate
        validate(ATTEMPT+1)
    retired={6:list(range(2,6)),12:list(range(6,12)),17:list(range(12,17)),
      18:[17],24:list(range(18,24)),31:list(range(25,31)),32:list(range(25,32)),36:[33,34,35],
      43:list(range(37,43)),48:list(range(44,48)),55:list(range(49,55)),61:list(range(56,61)),
      66:list(range(62,66)),74:list(range(68,73)),78:list(range(73,78)),84:list(range(79,84))}[ATTEMPT]
    first_attempts={6:[],12:[],17:[13],18:[13],24:[13,19],31:[13,19,25],32:[13,19,25],36:[13,19,25,33],
      43:[13,19,25,33,37],48:[13,19,25,33,37,44,47],
      55:[13,19,25,33,37,44,47,49,53],61:[13,19,25,33,37,44,47,49,53,56],
      66:[13,19,25,33,37,44,47,49,53,56,62],
      74:[13,19,25,33,37,44,47,49,53,56,62,67,72],
      78:[13,19,25,33,37,44,47,49,53,56,62,67,72,73,75],
      84:[13,19,25,33,37,44,47,49,53,56,62,67,72,73,75,79]}[ATTEMPT]
    firstSource={HERE/f'evidence/wholespace_{attempt:02d}'/name
      for attempt in first_attempts for name in ['sources.zip','sources.json']}
    finalReports=set() if ATTEMPT==6 else {'diagnostic.json','workspace_checks.json','final_workspace_checks.json','scope_application.json','history_recovery_checks.json'}
    if mode=='history-plan':
        from archive_history import protected
        folders=[HERE/f'evidence/wholespace_{n:02d}' for n in retired]
        listing=git('ls-tree','-r','-z','HEAD','--',*[p.relative_to(ROOT).as_posix() for p in folders]);blobs={}
        for row in listing.split(b'\0'):
            if row:
                head,p=row.split(b'\t',1);_,kind,oid=head.decode().split();assert kind=='blob';blobs[p.decode()]=oid
        files={}
        for folder in folders:
            assert read(folder/'observation.json')['unit']['MainPID']=='0'
            for p in folder.iterdir():
                if p.suffix=='.lean' or p.name in finalReports or p in firstSource:continue
                protected(p);assert p.is_file() and p.suffix in {'.json','.log','.zip'}
                rel=p.relative_to(ROOT).as_posix();data=p.read_bytes();files[rel]=dict(git_blob=blobs[rel],size=len(data),sha256=sha(data))
        assert set(files)=={p for p in blobs if not p.endswith('.lean') and Path(p).name not in finalReports and ROOT/p not in firstSource}
        keep={p for p in physical() if p.suffix=='.lean'}
        keep|={OUT/n for n in ['sources.zip','sources.json','diagnostic.json','workspace_checks.json']}
        keep|={HERE/f'evidence/wholespace_{i:02d}'/n for i in [1,ATTEMPT] for n in ['sources.zip','sources.json']}
        keep|={p for p in physical() if p.name in finalReports}
        keep|=firstSource
        retained={p.relative_to(ROOT).as_posix():dict(size=p.stat().st_size,sha256=sha(p.read_bytes())) for p in sorted(keep)}
        record=dict(schema_version=1,repository_root='.',created_date=date.today().isoformat(),
          scope=f'Reviewed whole-call supporting diagnostics {retired[0]:02d}-{retired[-1]:02d} duplicate non-Lean files only. Every physical Lean/draft, final report, first/latest procedure freeze and working source remains. No new proof acceptance or closure.',
          recovery_commit=git('rev-parse','HEAD').decode().strip(),recovery_tag=None,files=files,retained_worktree=retained,
          before=dict(files=len(physical()),bytes=sum(p.stat().st_size for p in physical())),archive=dict(files=len(files),bytes=sum(x['size'] for x in files.values())),
          proof_goal_resumed=False,verification_claims_changed=False,git_history_rewritten=False)
        target=HERE.parent/f'history/segments/wholespace-{ATTEMPT:02d}.index.json';assert not target.exists();write(target,record)
        print(json.dumps(dict(index=target.relative_to(ROOT).as_posix(),files=len(files),bytes=record['archive']['bytes'])));return
    assert mode=='server'
    from remote_audit import remote
    receipt=HERE/f'WHOLE_SPACE_SERVER_CLEANUP_{ATTEMPT:02d}.json';assert not receipt.exists()
    owned=[]
    for n in (range(1,6) if ATTEMPT==6 else retired):
        folder=HERE/f'evidence/wholespace_{n:02d}';launch=read(folder/'launch.json')
        assert read(folder/'observation.json')['unit']['MainPID']=='0'
        assert sha(evidence_bytes(folder/'sources.zip'))==launch['input_sha256']
        owned.append(dict(attempt=n,folder=launch['folder'],input_sha256=launch['input_sha256']))
    result=remote('''from pathlib import Path
import hashlib,json,subprocess,zipfile
sha=lambda d:hashlib.sha256(d).hexdigest()
home=Path.home().resolve();owned=OWNED;plans=[]
latest=home/LATEST
assert (latest/'diagnostic.json').is_file()
for item in owned:
    folder=Path(item['folder']);n=item['attempt']
    assert folder==home/f'codex-bfs-paper-20261117-s04-wholespace-{n:02d}' and folder!=latest
    assert not folder.is_symlink() and folder.resolve().parent==home
    state=dict(l.split('=',1) for l in subprocess.check_output(['systemctl','--user','show',folder.name+'.service','--property=MainPID','--property=ActiveState'],text=True).splitlines())
    assert state['MainPID']=='0' and state['ActiveState'] in ['inactive','failed']
    assert sha((folder/'input.zip').read_bytes())==item['input_sha256']
    build=folder/'build';assert not build.is_symlink() and build.resolve().parent==folder.resolve()
    with zipfile.ZipFile(folder/'input.zip') as z:
        manifest=json.loads(z.read('sources.json'))
        for module,entry in manifest['sources'].items():
            p=build/(module+'.lean');assert not p.is_symlink() and sha(p.read_bytes())==entry['sha256']
    objects=[]
    for p in build.iterdir():
        if p.name.endswith(('.olean','.olean.private','.olean.server','.ilean')):
            assert p.is_file() and not p.is_symlink() and p.resolve().parent==build.resolve()
            objects.append((p,p.stat().st_size))
    assert not (folder/'retired_objects.json').exists()
    plans.append((folder,item,len(manifest['sources']),objects))
reports=[]
for folder,item,sources,objects in plans:
    for p,size in objects:assert p.stat().st_size==size;p.unlink()
    report=dict(folder=str(folder),input_sha256=item['input_sha256'],source_files_preserved=sources,derived_files_removed=len(objects),derived_bytes_removed=sum(size for _,size in objects),inputs_sources_and_logs_preserved=True)
    (folder/'retired_objects.json').write_text(json.dumps(report,indent=2)+'\\n');reports.append(report)
print(json.dumps(dict(status='reviewed_terminal_support_objects_retired',reports=reports,derived_bytes_removed=sum(r['derived_bytes_removed'] for r in reports),latest_working_cache_preserved=True,accepted_caches_preserved=True,other_research_untouched=True)))
'''.replace('OWNED',repr(owned)).replace('LATEST',repr(f'codex-bfs-paper-20261117-s04-wholespace-{ATTEMPT:02d}')))
    write(receipt,result);print(json.dumps({k:result[k] for k in ['status','derived_bytes_removed','latest_working_cache_preserved','accepted_caches_preserved']}))
if __name__=='__main__':main()
