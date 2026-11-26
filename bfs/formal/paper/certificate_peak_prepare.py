"""Freeze the D4 actual certificate-heap peak/initialized ownership target.

This is an existing D4 dependency, not full word/scratch space acceptance.
All source node-heap writes are explicitly observed in the frozen program.
"""
from pathlib import Path
import hashlib,json,re,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda d:hashlib.sha256(d).hexdigest()
def write(p,v):p.write_bytes((json.dumps(v,indent=2)+'\n').encode())
def validate(attempt):
    assert 1<=attempt<=10,'More than ten submissions require a further source-bound strategy review.'
    if attempt>6:
        review=json.loads((HERE/'evidence/certificatepeak_review_06/review.json').read_bytes())
        assert review['reviewed_attempts']==list(range(1,7)) and review['next_attempts']==list(range(7,11))
        assert review['target_sha256']==sha((HERE/'CERTIFICATE_PEAK_TARGETS.json').read_bytes())
        for item in review['diagnostics']:
            for key in ['launch','failure']:
                assert sha((HERE/item[key+'_path']).read_bytes())==item[key+'_sha256']
def check_target():
    t=json.loads((HERE/'CERTIFICATE_PEAK_TARGETS.json').read_bytes())
    for key in ['program','model']:assert sha((ROOT/t[key]).read_bytes())==t[key+'_sha256']
    assert json.loads(json.dumps(declarations((ROOT/t['source']).read_bytes())))==t['targets']
    old=declarations((HERE/'PaperTimeClausesMean.lean').read_bytes())['initialized_correct_mean'][1]
    assert old==t['accepted_time_header'] and t['targets']['initialized_correct_mean'][1].startswith(old+' \u2227\n')
    return t
def main():
    require_memory_budget(history=False);mode=sys.argv[1]
    if mode=='final':
        attempt=int(sys.argv[2]);validate(attempt);target=check_target()
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('certificatepeakfinal',attempt)
        diagnostic=json.loads((HERE/f'evidence/certificatepeak_{attempt:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith('PaperCertificatePeak')]
        assert modules[-1]=='PaperCertificatePeakMean'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        pin=dict(path='bfs/formal/paper/CERTIFICATE_PEAK_TARGETS.json',sha256=sha((HERE/'CERTIFICATE_PEAK_TARGETS.json').read_bytes()))
        profile=dict(card='certificatepeakfinal',prefix='CERTIFICATE_PEAK',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],certificate_peak_contract=pin,
            task='D4 item 2: actual certificate node-heap peak through cut/correct/resume, initializer and initialized history ownership boundaries. Preserve all accepted time conclusions.',
            remaining='Full member/map/temporary/dictionary model-word space, remaining all-entry phase peaks and full D4; corrected component accounting; ordinary BFS and final publication gates.',
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/TIME_CLAUSES_ACCEPTED.json',sha256=sha((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,certificate_peak_contract=pin,
            helper_snapshot_after_successful_diagnostic=attempt,algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
            first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('CERTIFICATE_PEAK_PROFILE.json',profile),('CERTIFICATE_PEAK_FROZEN.json',frozen)]:
            p=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode();assert not p.exists() or p.read_bytes()==data;p.write_bytes(data)
        review=(HERE/'evidence/certificatepeak_review_06/review.json').read_bytes()
        p=HERE/'CERTIFICATE_PEAK_STRATEGY_REVIEW.json';assert not p.exists() or p.read_bytes()==review;p.write_bytes(review)
        print(json.dumps(dict(profile='bfs/formal/paper/CERTIFICATE_PEAK_PROFILE.json',diagnostic_attempt=attempt,acceptance_credit=False)));return
    if mode=='freeze':
        path=HERE/'CERTIFICATE_PEAK_TARGETS.json';assert not path.exists()
        out=HERE/'evidence/certificatepeak_00';out.mkdir(exist_ok=False)
        header=declarations((HERE/'PaperTimeClausesMean.lean').read_bytes())['initialized_correct_mean'][1]
        initial=header+''' \u2227
        PaperCertificatePeakModel.BoundaryTree schedule \u2227
        (\u2200 point,point\u2208PaperCertificatePeakProgram.initial (PaperFirstHitPass.neighbors graph.outgoing)
          (PaperFirstHitPass.neighbors graph.incoming) r V \u2192
          PaperCertificatePeakProgram.bounded point \u2227 PaperCertificatePeakProgram.nodes point\u22642*PaperTimeClausesModel.graphSize E V+3)'''
        preamble='''module
public import PaperCertificatePeakHistory

@[expose] public section

/-! D4 exact node-heap peak through the SAME source cut/correct/resume,
plus initialized actual-history ownership. Full member/map/scratch/primitive
word-space and whole-paper verification remain separate. -/
namespace DynamicLexBFS.PaperCertificatePeakMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

'''
        other='''theorem stored_update_peak (state : CertificateMachine.State Nat) (done : CertificateLeafMap.Map Nat) (T : Nat)
    (supported : StoredExecutable.Supported state) (input : List Nat) (ins : Bool) (pivot y r : Nat)
    (position : Nat \u2192 Option Nat) (succ pred : Nat \u2192 List Nat) (fuel : Nat) :
    let final:=StoredExecutable.update state done T supported input ins pivot y r position succ pred fuel
    \u2200 point,point\u2208PaperCertificatePeakProgram.update state done T supported input ins pivot y r position succ pred fuel \u2192
      PaperCertificatePeakProgram.bounded point \u2227 PaperCertificatePeakProgram.nodes point\u2264
        (CertificateFootprint.allocated state.certificate).length+
          (CertificateFootprint.allocated final.state.base.certificate).length+2 := by
  exact PaperCertificatePeakSource.update_bound state done T supported input ins pivot y r position succ pred fuel

theorem order_update_peak (ins : Bool) (E : Nat \u2192 Nat \u2192 Bool) (r pivot y : Nat)
    (V pre post : List Nat) (state : OrderCore.State Nat) (supported : StoredExecutable.Supported state.machine.base)
    (succ pred : Nat \u2192 List Nat) (model : OrderCore.Model E r V (pre++pivot::post) state)
    (root : r\u2208V) (unique : V.Nodup) (target : y\u2208V) (keep : y\u2209pre++[pivot]) (changed : E pivot y= !ins)
    (outgoing : \u2200 v w,w\u2208succ v \u2194 Dynamic.update ins E pivot y v w=true) (rows : \u2200 v,(succ v).Nodup)
    (incoming : \u2200 v p,p\u2208pred v \u2194 Dynamic.update ins E pivot y p v=true)
    (closed : Closed (Dynamic.update ins E pivot y) V) :
    \u2200 point,point\u2208PaperCertificatePeakProgram.order state supported ins pivot y r succ pred \u2192
      PaperCertificatePeakProgram.bounded point \u2227 PaperCertificatePeakProgram.nodes point\u2264
        2*PaperTimeClausesModel.graphSize E V+2*PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+8 := by
  exact PaperCertificatePeakBound.order_bound ins E r pivot y V pre post state supported succ pred model root unique target keep changed outgoing rows incoming closed

'''
        body=''' := by
  have checked:=PaperTimeClausesMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels addedLabels inputRoom
  obtain \u27e8same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound\u27e9:=checked
  have boundary:=PaperCertificatePeakHistory.boundaries schedule root unique support
  have initial:=PaperCertificatePeakBound.initial_bound E r V graph hg support root unique
  exact \u27e8same,final,cost,work,execution,lastData,model,invariant,actual,calls,mean,schedule,perCall,workBound,totalBound,boundary,initial\u27e9

end DynamicLexBFS.PaperCertificatePeakMean
'''
        source=(preamble+other+initial+body).encode();mainfile=HERE/'PaperCertificatePeakMean.lean';assert not mainfile.exists();mainfile.write_bytes(source)
        modules=['PaperCertificatePeakProgram','PaperCertificatePeakModel','PaperCertificatePeakMean']
        for module in modules:(out/(module+'.lean')).write_bytes((HERE/(module+'.lean')).read_bytes())
        target=dict(schema_version=1,card='certificatepeak',existing_D4_item='2: exact certificate-node ownership and actual update peak; not complete space',
            paper_claim_ids=['LEX:lem:size','LEX:complexity:certificate_space','LEX:extra:reclamation'],obligation_ids=['S04.space','S03.maintenance','S01.model'],
            frozen_before_supporting_proofs=True,program='bfs/formal/paper/PaperCertificatePeakProgram.lean',program_sha256=sha((HERE/'PaperCertificatePeakProgram.lean').read_bytes()),
            model='bfs/formal/paper/PaperCertificatePeakModel.lean',model_sha256=sha((HERE/'PaperCertificatePeakModel.lean').read_bytes()),
            source='bfs/formal/paper/PaperCertificatePeakMean.lean',targets=declarations(source),accepted_time_header=header,
            all_accepted_time_conclusions_preserved=True,full_simultaneous_word_space_proved=False,whole_paper_verified=False)
        write(path,target)
        driver=(HERE/'evidence/time_clauses_diagnostic_driver_v1.py').read_bytes()
        needle=b'codex-bfs-paper-20261117-s04-initializeddomain-final-02';assert driver.count(needle)==1
        (HERE/'evidence/certificate_peak_diagnostic_driver_v1.py').write_bytes(driver.replace(needle,b'codex-bfs-paper-20261117-s04-timeclauses-final-08'))
        operations=(HERE/'time_clauses_diagnostics.py').read_text().replace('from time_clauses_prepare import validate','from certificate_peak_prepare import validate')
        operations=operations.replace('timeclauses_','certificatepeak_').replace('s04-timeclauses-','s04-certificatepeak-').replace('time_clauses_diagnostic_driver_v1.py','certificate_peak_diagnostic_driver_v1.py')
        (HERE/'certificate_peak_diagnostics.py').write_bytes(operations.encode())
        check_target();print(json.dumps(dict(frozen=True,sha256=sha(path.read_bytes()),all_accepted_time_conclusions_preserved=True,acceptance_credit=False)));return
    attempt=int(mode);validate(attempt);check_target()
    accepted=json.loads((HERE/'TIME_CLAUSES_ACCEPTED.json').read_bytes());previous=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    new={p.stem for p in HERE.glob('PaperCertificatePeak*.lean')};sources={};names={};order=[]
    def visit(module):
        if module=='Std' or module in sources:return
        path=HERE/(module+'.lean') if module in new else HERE/previous['sources'][module]['path']
        data=path.read_bytes();digest=sha(data)
        assert data.startswith(b'module\n') and b'@[expose] public section' in data and len(data.splitlines())<=10000
        if module not in new:assert digest==previous['sources'][module]['sha256']
        text=data.decode();assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',text)
        for dep in re.findall(r'^public import (\w+)\s*$',text,re.M):visit(dep)
        namespace=re.findall(r'^namespace ([\w.]+)',text,re.M);assert len(namespace)==1
        names[module]=[namespace[0]+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M)]
        sources[module]=dict(path=path.relative_to(HERE).as_posix(),sha256=digest);order.append(module)
    roots=sys.argv[2:] or ['PaperCertificatePeakMean']
    for module in roots:assert module in new;visit(module)
    launch=json.loads((HERE/'evidence/timeclausesfinal_08/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,roots=roots,source_pairs={},
        task='D4 exact certificate node-heap peak and initialized ownership; diagnostic only.',full_expected_runtime_proved=False,whole_paper_verified=False,
        reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/certificatepeak_{attempt:02d}';out.mkdir(exist_ok=False);write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',target_sha256=sha((HERE/'CERTIFICATE_PEAK_TARGETS.json').read_bytes()),declarations={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():z.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=attempt,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))
if __name__=='__main__':main()
