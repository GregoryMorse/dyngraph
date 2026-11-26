"""Fresh current-workspace receipt after indexed retirement and paper clarification."""
from pathlib import Path
import hashlib,json,os,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from evidence_storage import activate_history
from math_round import verify_accepted_record
from round_hygiene import privacy
sha=lambda d:hashlib.sha256(d).hexdigest()
def read(p):return json.loads(p.read_bytes())
def main():
    require_memory_budget(history=False)
    history=activate_history()
    try:accepted=verify_accepted_record(HERE/'TIME_CLAUSES_ACCEPTED.json')
    finally:history.close()
    assert accepted['lexbfs_paper_time_clauses_proved'] and not accepted['simultaneous_model_space_proved']
    out=(ROOT/accepted['result_path']).parent
    old=read(out/'workspace_checks.json')
    originals=dict(old['private_originals_preserved'])
    paper=read(HERE/'TIME_CLAUSES_PROTOTYPE_DISCLOSURE.json')
    originals[paper['previous_revision']]=paper['previous_sha256']
    originals[paper['current']]=paper['current_sha256']
    for p,digest in originals.items():assert sha((ROOT/p).read_bytes())==digest,p
    text=(ROOT/paper['current']).read_bytes().decode()
    assert text.count('The corrected update pseudocode also has')==2
    inventory=[];archives=[]
    # activate_history retains virtual Path glob/read adapters after closing
    # its Git process. Native walk enumerates exactly current on-disk files;
    # recovery of retired bytes is checked separately, not published as physical.
    physical=sorted(Path(base)/name for base,_,names in os.walk(ROOT/'bfs',followlinks=False) for name in names)
    for p in physical:
        assert p.is_file()
        assert p.suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'}
        if p.suffix.lower()=='.lean':
            data=p.read_bytes();lines=len(data.splitlines());assert lines<=10000
            inventory.append(dict(path=p.relative_to(ROOT).as_posix(),lines=lines,sha256=sha(data)))
        if p.suffix.lower()=='.zip':
            count=0
            with zipfile.ZipFile(p) as z:
                for member in z.infolist():
                    assert Path(member.filename).suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.doc','.docx','.odt'},(str(p),member.filename)
                    if member.filename.lower().endswith('.lean'):
                        assert len(z.read(member).splitlines())<=10000;count+=1
            archives.append(dict(path=p.relative_to(ROOT).as_posix(),sha256=sha(p.read_bytes()),lean_members=count))
    assert len(inventory)==old['physical_lean_files'] and max(inventory,key=lambda x:x['lines'])==old['largest_physical_lean']
    ledger=read(ROOT/'bfs/COMPLETION_LEDGER.json');closures=read(HERE/'claim_closures.json')['claims']
    assert ledger['counts']['completed_major_mathematical_obligations']==4 and len(closures)==12
    assert ledger['major_obligation_closures']==read(HERE/'OBLIGATION_CLOSURES.json')['closures']
    for key in ['LEX:thm:complexity','LEX:complexity:certificate_space']:
        assert not next(c for c in ledger['paper_claims'] if c['id']==key)['mathematical_claim_complete']
    _,bfs,other=privacy();assert not bfs
    result=dict(status='passed',scope='BFS only after evidence retirement and prototype-phase disclosure',
        accepted_evidence_sha256=sha((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes()),
        physical_lean_files=len(inventory),largest_physical_lean=max(inventory,key=lambda x:x['lines']),
        every_Lean_and_archive_member_within_10000_lines=True,archives=archives,private_originals_preserved=originals,
        physical_file_enumeration='Native os.walk; virtual retired paths are covered separately by the recovery receipt.',
        checker_source_sha256=sha(Path(__file__).read_bytes()),
        bfs_privacy_findings=bfs,other_project_privacy_findings=other,registered_mathematical_claims=12,completed_major_obligations=4,
        retired_input_recovery=read(out/'history_recovery_checks.json'),simultaneous_space_proved=False,whole_paper_verified=False,whole_monorepo_ready=False)
    (out/'final_workspace_checks.json').write_bytes((json.dumps(result,indent=2)+'\n').encode())
    print(json.dumps({k:result[k] for k in ['status','physical_lean_files','largest_physical_lean','bfs_privacy_findings','other_project_privacy_findings']}))
if __name__=='__main__':main()
