"""Freeze D3's literal paper time target before helpers; bounded diagnostics only."""
from pathlib import Path
import hashlib,json,re,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations
sha=lambda data:hashlib.sha256(data).hexdigest()
def write(path,value):path.write_bytes((json.dumps(value,indent=2)+'\n').encode())
def validate(attempt):
    assert 1<=attempt<=12,'A further submission requires a new source-bound review without resetting the counter.'
    if attempt<=6:return
    from round_hygiene import raw_read
    review=json.loads(raw_read(HERE/'TIME_CLAUSES_STRATEGY_REVIEW.json'))
    assert review['after_submission']==6 and attempt in review['next_approach_submissions'] and not review['counter_reset']
    assert review['frozen_target_sha256']==sha((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes())
    assert review['new_strategy_id']=='typed_scalar_bounds_before_dependent_history_induction' and not review['targets_weakened']
    assert review['failed_log_sha256']==sha(raw_read(HERE/'evidence/timeclauses_06/compile_PaperTimeClausesBounds.log'))
    assert review['resource_caps_unchanged'] and review['strict_linter_unchanged']
    for module,item in review['source_snapshot'].items():
        data=item['source_utf8'].encode();assert sha(data)==item['sha256'] and len(data.splitlines())<=10000
def check_target():
    target=json.loads((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes())
    assert sha((HERE/'PaperTimeClausesModel.lean').read_bytes())==target['model_sha256']
    current=declarations((HERE/'PaperTimeClausesMean.lean').read_bytes())
    assert current=={'initialized_correct_mean':('theorem',target['target_header'])}
    old=declarations((HERE/'PaperInitializedDomainMean.lean').read_bytes())['initialized_correct_mean'][1]
    assert old==target['accepted_initialized_header']
    assert target['target_header'].startswith(old+' ∧\n')
    return target
def main():
    require_memory_budget(history=False)
    mode=sys.argv[1]
    if mode=='final':
        attempt=int(sys.argv[2]);validate(attempt);target=check_target()
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('timeclausesfinal',attempt)
        diagnostic=json.loads((HERE/f'evidence/timeclauses_{attempt:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith('PaperTimeClauses')]
        assert modules[-1]=='PaperTimeClausesMean'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        profile=dict(card='timeclausesfinal',prefix='TIME_CLAUSES',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
            task='D3 deliverable 4: literal active suffix, inert, registration and global n+m expected time on the SAME actual initialized history with input-derived finite domains; preserve all accepted correctness/output/invariant/per-call/history conclusions.',
            remaining='D4 simultaneous certificate/model-record space; corrected component accounting; ordinary BFS S05-S07; final S08. This does not prove whole-paper completion.',
            time_clauses_contract=dict(path='bfs/formal/paper/TIME_CLAUSES_TARGETS.json',sha256=sha((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes())),
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/INITIALIZED_DOMAIN_ACCEPTED.json',sha256=sha((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,
            time_clauses_contract=profile['time_clauses_contract'],helper_snapshot_after_successful_diagnostic=attempt,
            algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
            first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('TIME_CLAUSES_PROFILE.json',profile),('TIME_CLAUSES_FROZEN.json',frozen)]:
            path=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode()
            assert not path.exists() or path.read_bytes()==data;path.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/TIME_CLAUSES_PROFILE.json',diagnostic_attempt=attempt,acceptance_credit=False)));return
    if mode=='freeze':
        path=HERE/'TIME_CLAUSES_TARGETS.json';assert not path.exists()
        out=HERE/'evidence/timeclauses_00';out.mkdir(exist_ok=False)
        old=declarations((HERE/'PaperInitializedDomainMean.lean').read_bytes())['initialized_correct_mean'][1]
        header=old+''' \u2227
      \u2203 schedule : Schedule r E V \u27e8graph,source.state\u27e9 actions final cost work,
        PaperTimeClausesModel.CallTree bits r
          (fun seed => PaperRawEntryProgram.fromInitializer (first seed).value) schedule \u2227
        work\u22643*PaperTimeClausesModel.total schedule \u2227
        PaperAffineHash.mean (fun seed => units (call seed))\u2264
          27670116110564327424*(PaperTimeClausesModel.graphSize E V+PaperTimeClausesModel.total schedule+1)*PaperAffineHash.samples width'''
        preamble='''module
public import PaperTimeClausesHistory

@[expose] public section

/-! Complete D3 time target frozen before new supporting proofs. Retain
every accepted initialized-domain conclusion, adding literal suffix/inert/
registration/global time clauses for that SAME actual history. -/
namespace DynamicLexBFS.PaperTimeClausesMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

'''
        body=''' := by
  have checked:=PaperInitializedDomainMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels addedLabels inputRoom
  obtain \u27e8same,final,cost,work,execution,lastData,model,invariant,actual,calls,bound\u27e9:=checked
  obtain \u27e8schedule,perCall,workBound,totalBound\u27e9:=PaperTimeClausesHistory.from_calls bits r E V graph actions hg support root unique
    (fun seed => PaperRawEntryProgram.fromInitializer (PaperInitializerMean.execute bits r V (PaperRowWordModel.native graph.outgoing)
      (PaperRowWordModel.native graph.incoming) fresh seed (old seed)).value) execution calls bound
  exact \u27e8same,final,cost,work,execution,lastData,model,invariant,actual,calls,bound,schedule,perCall,workBound,totalBound\u27e9

end DynamicLexBFS.PaperTimeClausesMean
'''
        source=(preamble+header+body).encode()
        mainpath=HERE/'PaperTimeClausesMean.lean';assert not mainpath.exists();mainpath.write_bytes(source)
        for module in ['PaperTimeClausesModel','PaperTimeClausesMean']:(out/(module+'.lean')).write_bytes((HERE/(module+'.lean')).read_bytes())
        target=dict(schema_version=1,card='timeclauses',existing_D3_deliverable=4,
            paper_claim_ids=['LEX:thm:complexity','LEX:complexity:probability','LEX:extra:registration','LEX:lem:noop','LEX:extra:mixed_sequences'],
            obligation_ids=['S01.model','S03.maintenance','S04.expectation'],frozen_before_new_supporting_proofs=True,
            entry_receipt='bfs/formal/paper/INITIALIZED_DOMAIN_ACCEPTED.json',entry_receipt_sha256=sha((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes()),
            model='bfs/formal/paper/PaperTimeClausesModel.lean',model_sha256=sha((HERE/'PaperTimeClausesModel.lean').read_bytes()),
            source='bfs/formal/paper/PaperTimeClausesMean.lean',source_sha256=sha(source),target_header=header,
            accepted_initialized_header=old,all_accepted_conclusion_text_preserved=True,
            no_new_program_primitive_law_future_invariant_visits_total_cost_or_space_assumption=True,
            simultaneous_model_space_proved=False,whole_paper_verified=False)
        write(path,target)
        driver=(HERE/'evidence/initialized_domain_diagnostic_driver_v1.py').read_bytes()
        before=b'codex-bfs-paper-20261117-s04-globaldomain-final-09';assert driver.count(before)==1
        (HERE/'evidence/time_clauses_diagnostic_driver_v1.py').write_bytes(driver.replace(before,b'codex-bfs-paper-20261117-s04-initializeddomain-final-02'))
        operations=(HERE/'initialized_domain_diagnostics.py').read_text()
        operations=operations.replace('from initialized_domain_prepare import validate','from time_clauses_prepare import validate')
        operations=operations.replace('initializeddomain_', 'timeclauses_').replace('s04-initializeddomain-', 's04-timeclauses-')
        operations=operations.replace('initialized_domain_diagnostic_driver_v1.py','time_clauses_diagnostic_driver_v1.py')
        (HERE/'time_clauses_diagnostics.py').write_bytes(operations.encode())
        check_target();print(json.dumps(dict(frozen=True,sha256=sha(path.read_bytes()),all_accepted_conclusions_preserved=True,acceptance_credit=False)));return
    attempt=int(mode);validate(attempt);check_target()
    accepted=json.loads((HERE/'INITIALIZED_DOMAIN_ACCEPTED.json').read_bytes())
    previous=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    assert sha((ROOT/accepted['result_path']).read_bytes())==accepted['result_sha256']
    new={p.stem for p in HERE.glob('PaperTimeClauses*.lean')}
    sources={};names={};order=[]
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
    roots=sys.argv[2:] or ['PaperTimeClausesMean']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/initializeddomainfinal_02/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,
        roots=roots,source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
        task='D3 literal time clauses on the same initialized execution: diagnostic only.',
        complete_target_path='bfs/formal/paper/TIME_CLAUSES_TARGETS.json',complete_target_sha256=sha((HERE/'TIME_CLAUSES_TARGETS.json').read_bytes()),
        reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/timeclauses_{attempt:02d}';out.mkdir(exist_ok=False)
    write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',complete_target_sha256=manifest['complete_target_sha256'],
        declarations={m:declarations((HERE/sources[m]['path']).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():z.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=attempt,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))
if __name__=='__main__':main()
