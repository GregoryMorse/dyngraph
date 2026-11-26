"""Freeze resident certificate/layout and real dictionary migration targets."""
from pathlib import Path
import hashlib,json,re,sys,zipfile
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda d:hashlib.sha256(d).hexdigest()
def write(p,v):p.write_bytes((json.dumps(v,indent=2)+'\n').encode())
def validate(n):assert 1<=n<=6,'A seventh submission needs a source-bound strategy review, without resetting the counter.'
def check_target():
    target=json.loads((HERE/'CERTIFICATE_SPACE_TARGETS.json').read_bytes())
    assert sha((HERE/'PaperCertificateSpaceModel.lean').read_bytes())==target['model_sha256']
    assert json.loads(json.dumps(declarations((HERE/'PaperCertificateSpaceMean.lean').read_bytes())))==target['targets']
    old=declarations((HERE/'PaperCertificatePeakMean.lean').read_bytes())['initialized_correct_mean'][1]
    assert old==target['accepted_header'] and target['targets']['initialized_correct_mean'][1].startswith(old+' \u2227\n')
    return target
def main():
    require_memory_budget(history=False);mode=sys.argv[1]
    if mode=='final':
        n=int(sys.argv[2]);validate(n);target=check_target()
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('certificatespacefinal',n)
        diagnostic=json.loads((HERE/f'evidence/certificatespace_{n:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith('PaperCertificateSpace')]
        assert modules[-1]=='PaperCertificateSpaceMean'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        pin=dict(path='bfs/formal/paper/CERTIFICATE_SPACE_TARGETS.json',sha256=sha((HERE/'CERTIFICATE_SPACE_TARGETS.json').read_bytes()))
        profile=dict(card='certificatespacefinal',prefix='CERTIFICATE_SPACE',new_modules=modules,certificate_space_contract=pin,
          paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
          task='D4 resident certificate payload/map support and standard word-layout bounds on the same initialized history; deterministic existing dictionary occupancy and split/merge peak-space laws.',
          remaining='Whole-call certificate/member/map/fringe/walk/reset scratch ownership and lifetimes, remaining initialization/registration/normalization/entry peaks and final total-space composition; full D4 and whole-paper completion remain open.',
          supplemental_dependency_receipts=[dict(path='bfs/formal/paper/CERTIFICATE_PEAK_ACCEPTED.json',sha256=sha((HERE/'CERTIFICATE_PEAK_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,certificate_space_contract=pin,
          helper_snapshot_after_successful_diagnostic=n,algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
          first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('CERTIFICATE_SPACE_PROFILE.json',profile),('CERTIFICATE_SPACE_FROZEN.json',frozen)]:
            p=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode();assert not p.exists() or p.read_bytes()==data;p.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/CERTIFICATE_SPACE_PROFILE.json',diagnostic_attempt=n,acceptance_credit=False)));return
    if mode=='freeze':
        target=HERE/'CERTIFICATE_SPACE_TARGETS.json';assert not target.exists()
        out=HERE/'evidence/certificatespace_00';out.mkdir(exist_ok=False)
        old=declarations((HERE/'PaperCertificatePeakMean.lean').read_bytes())['initialized_correct_mean'][1]
        header=old+' \u2227\n        PaperCertificateSpaceModel.ResidentTree schedule'
        start='''module
public import PaperCertificateSpaceHistory

@[expose] public section

/-! D4: actual resident certificate ownership, members and finite map support,
plus standard dictionary resident/migration storage. All previous initialized
correctness/time/node-peak conclusions remain. Whole update scratch space is
not discharged by a resident-state theorem. -/
namespace DynamicLexBFS.PaperCertificateSpaceMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram PaperRawHistoryModel

theorem stored_words (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (state : OrderCore.State Nat)
    (model : OrderCore.Model E r V order state) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    PaperCertificateSpaceModel.Resident E V state.machine := by
  exact PaperCertificateSpaceResident.bound E r V order state model root unique closed

theorem dictionary_words {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) :
    PaperCertificateSpaceModel.dictionaryWords state≤5*records.length+5 ∧
      ∀ b,2*PaperLinearCursor.capacity state.cursor≤b → state.table b=[] := by
  exact PaperCertificateSpaceDictionary.bound seed state records model room

theorem split_peak {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) :
    ∀ point,point∈PaperCertificateSpaceModel.splitPoints state seed → point≤16*records.length+32 := by
  exact PaperCertificateSpaceDictionary.split_bound seed state records model room

theorem merge_peak {width : Nat} (seed : PaperAffineHash.Seed width) (state : PaperLinearDictionary.State)
    (records : List PaperHashBuckets.Entry) (model : PaperLinearDictionary.Model seed state records)
    (room : state.cursor.bits+1≤width) (shrinks : 1<PaperLinearCursor.capacity state.cursor) :
    ∀ point,point∈PaperCertificateSpaceModel.mergePoints state → point≤16*records.length+32 := by
  exact PaperCertificateSpaceDictionary.merge_bound seed state records model room shrinks

'''
        body=''' := by
  have checked:=PaperCertificatePeakMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels addedLabels inputRoom
  obtain ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial⟩:=checked
  have resident:=PaperCertificateSpaceHistory.boundaries schedule root unique support
  exact ⟨same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial,resident⟩

end DynamicLexBFS.PaperCertificateSpaceMean
'''
        path=HERE/'PaperCertificateSpaceMean.lean';assert not path.exists();path.write_bytes((start+header+body).encode())
        for name in ['PaperCertificateSpaceMean','PaperCertificateSpaceModel']:(out/(name+'.lean')).write_bytes((HERE/(name+'.lean')).read_bytes())
        write(target,dict(schema_version=1,card='certificatespace',paper_claim_ids=['LEX:lem:size','LEX:complexity:certificate_space'],
          obligation_ids=['S01.model','S03.maintenance','S04.space'],frozen_before_supporting_proofs=True,model_sha256=sha((HERE/'PaperCertificateSpaceModel.lean').read_bytes()),
          targets=declarations(path.read_bytes()),accepted_header=old,all_accepted_conclusions_preserved=True,
          full_simultaneous_update_word_space_proved=False,whole_paper_verified=False))
        driver=(HERE/'evidence/certificate_peak_diagnostic_driver_v1.py').read_bytes()
        needle=b'codex-bfs-paper-20261117-s04-timeclauses-final-08';assert driver.count(needle)==1
        (HERE/'evidence/certificate_space_diagnostic_driver_v1.py').write_bytes(driver.replace(needle,b'codex-bfs-paper-20261117-s04-certificatepeak-final-09'))
        ops=(HERE/'certificate_peak_diagnostics.py').read_bytes().replace(b'certificate_peak_prepare',b'certificate_space_prepare')
        ops=ops.replace(b'certificatepeak_',b'certificatespace_').replace(b's04-certificatepeak-',b's04-certificatespace-').replace(b'certificate_peak_diagnostic_driver_v1.py',b'certificate_space_diagnostic_driver_v1.py')
        (HERE/'certificate_space_diagnostics.py').write_bytes(ops)
        check_target();print(json.dumps(dict(frozen=True,target_sha256=sha(target.read_bytes()),acceptance_credit=False)));return
    n=int(mode);validate(n);check_target()
    accepted=json.loads((HERE/'CERTIFICATE_PEAK_ACCEPTED.json').read_bytes());prior=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    new={p.stem for p in HERE.glob('PaperCertificateSpace*.lean')};sources={};names={};order=[]
    def visit(m):
        if m=='Std' or m in sources:return
        p=HERE/(m+'.lean') if m in new else HERE/prior['sources'][m]['path'];data=p.read_bytes();digest=sha(data)
        assert data.startswith(b'module\n') and b'@[expose] public section' in data and len(data.splitlines())<=10000
        if m not in new:assert digest==prior['sources'][m]['sha256']
        txt=data.decode();assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',txt)
        for dep in re.findall(r'^public import (\w+)\s*$',txt,re.M):visit(dep)
        ns=re.findall(r'^namespace ([\w.]+)',txt,re.M);assert len(ns)==1
        names[m]=[ns[0]+'.'+t for t in re.findall(r'^theorem (\w+)',txt,re.M)];sources[m]=dict(path=p.relative_to(HERE).as_posix(),sha256=digest);order.append(m)
    roots=sys.argv[2:] or ['PaperCertificateSpaceMean']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/certificatepeakfinal_09/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,roots=roots,source_pairs={},
      task='D4 resident certificate/member/map support and dictionary migration space; diagnostic only.',full_expected_runtime_proved=False,whole_paper_verified=False,
      reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/certificatespace_{n:02d}';out.mkdir(exist_ok=False);write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',target_sha256=sha((HERE/'CERTIFICATE_SPACE_TARGETS.json').read_bytes()),
      declarations={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for m,item in sources.items():z.writestr('source/'+m+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=n,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),acceptance_credit=False)))
if __name__=='__main__':main()
