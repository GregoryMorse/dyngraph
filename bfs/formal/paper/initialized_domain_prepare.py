"""Freeze the literal initialized-domain target before supporting proofs.

Only INITIAL input-derived numeric margins replace the old Safe/word/room
premises. Existing output, state, every-call and expectation clauses remain.
Diagnostic compilation is not formal acceptance.
"""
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
    assert 1<=attempt<=6,'A seventh submission requires a source-bound review, without resetting the counter.'

def check_target():
    target=json.loads((HERE/'INITIALIZED_DOMAIN_TARGETS.json').read_bytes())
    assert sha((HERE/'PaperInitializedDomainModel.lean').read_bytes())==target['model_sha256']
    current=declarations((HERE/'PaperInitializedDomainMean.lean').read_bytes())
    assert current=={'initialized_correct_mean':('theorem',target['target_header'])}
    old=declarations((HERE/'PaperRawHistoryMean.lean').read_bytes())['initialized_correct_mean'][1]
    assert old==target['accepted_initialized_header']
    assert target['target_header'].split(' :\n    let source :=',1)[1]==old.split(' :\n    let source :=',1)[1]
    return target

def main():
    require_memory_budget(history=False)
    mode=sys.argv[1]
    if mode=='final':
        attempt=int(sys.argv[2]);validate(attempt);target=check_target()
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('initializeddomainfinal',attempt)
        diagnostic=json.loads((HERE/f'evidence/initializeddomain_{attempt:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith('PaperInitializedDomain')]
        assert modules[-1]=='PaperInitializedDomainMean'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        profile=dict(card='initializeddomainfinal',prefix='INITIALIZED_DOMAIN',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
            task='Complete D4 item 1: derive initializer counters/length envelope, own word/dictionary margins and every raw-history prefix domain from actual input graph/records/universe/API actions, and compose with the unchanged complete initialized-history correctness, per-call and summed mean conclusions. Prove an explicit logarithmic word choice.',
            remaining='D3/S04 literal setup/API/probability/time-clause reconciliation; D4 simultaneous mathematical storage and primitive-space composition; corrected components; ordinary BFS S05-S07; final S08. This does not itself close whole-paper or simultaneous-space claims.',
            initialized_input_domain_instantiation_proved=True,global_numeric_domains_proved=True,simultaneous_model_space_proved=False,
            initialized_domain_contract=dict(path='bfs/formal/paper/INITIALIZED_DOMAIN_TARGETS.json',sha256=sha((HERE/'INITIALIZED_DOMAIN_TARGETS.json').read_bytes())),
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/GLOBAL_DOMAIN_ACCEPTED.json',sha256=sha((HERE/'GLOBAL_DOMAIN_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,
            initialized_domain_contract=profile['initialized_domain_contract'],helper_snapshot_after_successful_diagnostic=attempt,
            algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
            first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('INITIALIZED_DOMAIN_PROFILE.json',profile),('INITIALIZED_DOMAIN_FROZEN.json',frozen)]:
            path=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode()
            assert not path.exists() or path.read_bytes()==data;path.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/INITIALIZED_DOMAIN_PROFILE.json',diagnostic_attempt=attempt,acceptance_credit=False)));return
    if mode=='freeze':
        path=HERE/'INITIALIZED_DOMAIN_TARGETS.json';assert not path.exists()
        out=HERE/'evidence/initializeddomain_00';out.mkdir(exist_ok=False)
        old=declarations((HERE/'PaperRawHistoryMean.lean').read_bytes())['initialized_correct_mean'][1]
        before=old.split('    (wordRoom :',1)[0]
        after=old.split(' :\n    let source :=',1)[1]
        added='''    (addedLabels : \u2200 action,action\u2208actions \u2192 \u2200 v,v\u2208PaperRawEntryModel.vertices action \u2192 PaperMemberWordModel.Vertex bits v)
    (inputRoom : PaperGlobalDomainModel.need (PaperInitializedDomainModel.envelope graph V records)
      V.length actions.length<2^bits) :
    let source :='''
        header=before+added+after
        preamble='''module
public import PaperInitializedDomainBounds

@[expose] public section

/-! D4 item 1: initialized actual history with numeric legality derived
from input graph/records/universe and finite API actions. Preserve every
accepted output/invariant/per-call/history-mean clause; assume no Safe,
future state, visit count, total complexity or simultaneous space. -/
namespace DynamicLexBFS.PaperInitializedDomainMean
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter PaperBankProgram
open PaperRawHistoryModel

'''
        proof=''' := by
  have margins:=PaperInitializedDomainBounds.establish bits E r V graph actions hg support root unique records hw hb addedLabels inputRoom
  exact PaperRawHistoryMean.initialized_correct_mean bits E r V graph actions hg support root unique records cursors fresh old initialRows
    outRep outClosed inRep inClosed hw hb labels margins.1 margins.2.1 margins.2.2

end DynamicLexBFS.PaperInitializedDomainMean
'''
        source=(preamble+header+proof).encode()
        mainpath=HERE/'PaperInitializedDomainMean.lean';assert not mainpath.exists();mainpath.write_bytes(source)
        for module in ['PaperInitializedDomainModel','PaperInitializedDomainMean']:(out/(module+'.lean')).write_bytes((HERE/(module+'.lean')).read_bytes())
        record=dict(schema_version=1,card='initializeddomain',existing_D4_item=1,
            paper_claim_ids=['LEX:thm:complexity','LEX:complexity:probability','LEX:extra:mixed_sequences','LEX:extra:registration'],
            obligation_ids=['S01.model','S04.expectation'],
            frozen_before_new_supporting_proofs=True,
            entry_receipt='bfs/formal/paper/GLOBAL_DOMAIN_ACCEPTED.json',entry_receipt_sha256=sha((HERE/'GLOBAL_DOMAIN_ACCEPTED.json').read_bytes()),
            model='bfs/formal/paper/PaperInitializedDomainModel.lean',model_sha256=sha((HERE/'PaperInitializedDomainModel.lean').read_bytes()),
            source='bfs/formal/paper/PaperInitializedDomainMean.lean',source_sha256=sha(source),target_header=header,
            accepted_initialized_header=old,all_accepted_conclusion_text_preserved=True,
            removed_premises=['Safe over all mathematical prefixes','initializer Cell word margin','initializer dictionary Room'],
            replacement='Word-sized action labels and one polynomial input-computable margin using actual input adjacency counters/records and initial graph volume.',
            no_future_invariant_execution_visits_total_cost_or_space_assumption=True,
            simultaneous_model_space_proved=False,whole_paper_verified=False)
        write(path,record)
        driver=(HERE/'evidence/global_domain_diagnostic_driver_v1.py').read_bytes()
        before=b'codex-bfs-paper-20261117-s04-rawhistory-final-10';assert driver.count(before)==1
        (HERE/'evidence/initialized_domain_diagnostic_driver_v1.py').write_bytes(driver.replace(before,b'codex-bfs-paper-20261117-s04-globaldomain-final-09'))
        operations=(HERE/'global_domain_diagnostics.py').read_text()
        operations=operations.replace('from global_domain_prepare import validate','from initialized_domain_prepare import validate')
        operations=operations.replace('globaldomain_', 'initializeddomain_').replace('s04-globaldomain-', 's04-initializeddomain-')
        operations=operations.replace('global_domain_diagnostic_driver_v1.py','initialized_domain_diagnostic_driver_v1.py')
        (HERE/'initialized_domain_diagnostics.py').write_bytes(operations.encode())
        check_target();print(json.dumps(dict(frozen=True,sha256=sha(path.read_bytes()),complete_conclusions_preserved=True,acceptance_credit=False)));return
    attempt=int(mode);validate(attempt);target=check_target()
    accepted=json.loads((HERE/'GLOBAL_DOMAIN_ACCEPTED.json').read_bytes())
    previous=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    assert sha((ROOT/accepted['result_path']).read_bytes())==accepted['result_sha256']
    new={p.stem for p in HERE.glob('PaperInitializedDomain*.lean')}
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
    roots=sys.argv[2:] or ['PaperInitializedDomainMean']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/globaldomainfinal_09/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,
        roots=roots,source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
        task='D4 complete initialized finite domains: source-bound diagnostic only.',
        complete_target_path='bfs/formal/paper/INITIALIZED_DOMAIN_TARGETS.json',
        complete_target_sha256=sha((HERE/'INITIALIZED_DOMAIN_TARGETS.json').read_bytes()),
        reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/initializeddomain_{attempt:02d}';out.mkdir(exist_ok=False)
    write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',complete_target_sha256=manifest['complete_target_sha256'],
        declarations={m:declarations((HERE/sources[m]['path']).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():z.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=attempt,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))

if __name__=='__main__':main()
