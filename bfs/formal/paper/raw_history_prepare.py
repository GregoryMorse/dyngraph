"""Freeze/check the complete initialized-history targets before helpers.

Each numbered input is diagnostic only. Six submissions per approach, no
future state/cost assumption, and canonical acceptance remains mandatory.
"""
from pathlib import Path
import hashlib,json,re,sys,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations,raw_read

def sha(data):return hashlib.sha256(data).hexdigest()
def write(path,value):path.write_bytes((json.dumps(value,indent=2)+'\n').encode())

def check_target():
    target_path=HERE/'RAW_HISTORY_TARGETS.json'
    target=json.loads(target_path.read_bytes())
    assert sha((ROOT/target['algorithm_source']).read_bytes())==target['algorithm_source_sha256']
    model=(ROOT/target['numeric_domain_and_per_call_spec']).read_bytes()
    if sha(model)!=target['numeric_domain_and_per_call_spec_sha256']:
        repair=json.loads((HERE/'RAW_HISTORY_PRESENTATION_REPAIR.json').read_bytes())
        original=(HERE/'evidence/rawhistory_00/PaperRawHistoryModel.lean').read_bytes()
        assert sha(original)==target['numeric_domain_and_per_call_spec_sha256']==repair['original_sha256']
        presented=repair['after_source_utf8'].encode()
        assert original==repair['before_source_utf8'].encode() and sha(presented)==repair['current_sha256']
        binder=json.loads((HERE/'RAW_HISTORY_BINDER_REPAIR.json').read_bytes())
        assert model==presented.replace(b'nextOrder hm hr hn hs hnext tail =>',b'_nextOrder hm hr hn hs _hnext tail =>')
        assert model==binder['after_source_utf8'].encode() and presented==binder['before_source_utf8'].encode()
        assert sha(model)==binder['current_sha256'] and binder['alpha_only_unused_pattern_names']
        assert sha(raw_read(ROOT/binder['failed_log']))==binder['failed_log_sha256']
        assert repair['proof_schedule_only_runtime_unchanged']
        assert model.startswith(original.split(b'def Fits',1)[0])
        assert repair['literal_nil_cons_rules_preserved'] and not repair['mathematical_cost_or_domain_inequalities_changed']
        connection=(HERE/'evidence/rawhistory_00/PaperRawHistorySchedule.lean').read_bytes()
        assert sha(connection)==repair['connection_source_sha256']
        erased=json.loads((HERE/'RAW_HISTORY_ERASE_REPAIR.json').read_bytes())
        current=(HERE/'PaperRawHistorySchedule.lean').read_bytes()
        assert connection==erased['before_source_utf8'].encode() and current==erased['after_source_utf8'].encode()
        assert sha(current)==erased['current_sha256'] and erased['same_proof_statement_no_extra_premise']
        old_declarations=declarations(connection);new_declarations=declarations(current)
        assert all(new_declarations[n]==v for n,v in old_declarations.items() if n!='erase')
        assert sha(raw_read(ROOT/repair['failed_log']))==repair['failed_log_sha256']
    current_targets=json.loads(json.dumps(declarations((ROOT/target['source']).read_bytes())))
    expected_targets=target['targets']
    if current_targets!=expected_targets:
        repair=json.loads((HERE/'RAW_HISTORY_EXISTS_REPAIR.json').read_bytes())
        assert repair['before']==expected_targets and repair['after']==current_targets
        for name,(kind,header) in expected_targets.items():
            fixed=header.replace('\u2203 final cost work (execution : ','\u2203 final cost work, \u2203 execution : ').replace(') (lastData : Witness),',', \u2203 lastData : Witness,')
            assert current_targets[name]==[kind,fixed]
        assert repair['only_existential_binder_separators_changed'] and not repair['quantifiers_hypotheses_or_conclusions_changed']
        assert sha(raw_read(ROOT/repair['failed_log']))==repair['failed_log_sha256']
    return target

def main():
    require_memory_budget(history=False)
    target_path=HERE/'RAW_HISTORY_TARGETS.json'
    if sys.argv[1]=='final':
        attempt=int(sys.argv[2])
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('rawhistoryfinal',attempt)
        target=check_target()
        diagnostic=json.loads((HERE/f'evidence/rawhistory_{attempt:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith('PaperRawHistory')]
        assert modules[-1]=='PaperRawHistoryMean'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        repairs=['RAW_HISTORY_PATTERN_REPAIR.json','RAW_HISTORY_PATTERN_REPAIR_V2.json','RAW_HISTORY_PRESENTATION_REPAIR.json',
            'RAW_HISTORY_BINDER_REPAIR.json','RAW_HISTORY_ERASE_REPAIR.json','RAW_HISTORY_EXISTS_REPAIR.json']
        profile=dict(card='rawhistoryfinal',prefix='RAW_HISTORY',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
            task='Complete initialized raw API history composition on actual returned states, deriving every call common representation and unconditioned retained-seed mean, final invariant and summed cost. Existing D3 deliverable 3 under explicit numeric-only history legality; global domains and simultaneous space remain D4.',
            remaining=target['remaining_after_this_package'],global_numeric_domains_proved=False,simultaneous_model_space_proved=False,
            prehelper_history_contract=dict(path=target_path.relative_to(ROOT).as_posix(),sha256=sha(target_path.read_bytes())),
            required_history_repairs=repairs,
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/RAW_ENTRY_ACCEPTED.json',sha256=sha((HERE/'RAW_ENTRY_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,
            complete_target_frozen_before_helpers=profile['prehelper_history_contract'],helper_snapshot_after_successful_diagnostic=attempt,
            algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
            first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('RAW_HISTORY_PROFILE.json',profile),('RAW_HISTORY_FROZEN.json',frozen)]:
            path=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode()
            assert not path.exists() or path.read_bytes()==data
            path.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/RAW_HISTORY_PROFILE.json',complete_targets_preserved_modulo_disclosed_syntax=True,diagnostic_attempt=attempt,acceptance_credit=False)));return
    if sys.argv[1]=='freeze':
        assert not target_path.exists()
        folder=HERE/'evidence/rawhistory_00';folder.mkdir(exist_ok=False)
        files=['PaperRawHistoryProgram','PaperRawHistoryModel','PaperRawHistoryMean']
        for module in files:(folder/(module+'.lean')).write_bytes((HERE/(module+'.lean')).read_bytes())
        target=dict(schema_version=1,card='rawhistory',existing_D3_deliverable=3,
            paper_claim_ids=['LEX:thm:correct','LEX:thm:complexity','LEX:complexity:probability','LEX:extra:mixed_sequences','LEX:extra:registration','LEX:lem:noop'],
            obligation_ids=['S03.maintenance','S04.expectation'],
            frozen_before_supporting_proofs=True,
            source='bfs/formal/paper/PaperRawHistoryMean.lean',
            targets=declarations((HERE/'PaperRawHistoryMean.lean').read_bytes()),
            algorithm_source='bfs/formal/paper/PaperRawHistoryProgram.lean',
            algorithm_source_sha256=sha((HERE/'PaperRawHistoryProgram.lean').read_bytes()),
            numeric_domain_and_per_call_spec='bfs/formal/paper/PaperRawHistoryModel.lean',
            numeric_domain_and_per_call_spec_sha256=sha((HERE/'PaperRawHistoryModel.lean').read_bytes()),
            model='Existing costed word-RAM/ADT and justified retained-seed dictionary law. Witness bundles existing proof indices; Footprint is a numeric length envelope, not simultaneous model space.',
            actual_execution='RawHistoryProgram.run threads every RawEntryProgram.step returned state; initialized executes the accepted initializer before this same run. End tests and loop/control allowances are charged.',
            probability='One uniform retained affine seed. Common initial graph, universe and finite API actions; every call derives a common logical state/records across all seeds. Total and individual means are unconditioned. No latency-conditioned or secret-hash-adaptive adversary claim.',
            domain_boundary='Safe quantifies numeric source word/counter/length margins over mathematical prefixes. It supplies no future representation, invariant, execution existence, visits, expected cost or space. D4 must instantiate global finite-word/address legality and simultaneous model space.',
            no_new_representation_or_backend_gate=True,
            required_exit='Both complete targets, actual initialized/source-history equality, every call representation and mean, final invariant, history expectation; canonical source/exact-type/allowed-axiom/fresh imported-kernel audit.',
            remaining_after_this_package='D3 quantifier/manuscript reconciliation; D4 global domains and simultaneous mathematical space; corrected component accounting; ordinary BFS S05-S07; final S08. No whole expected-runtime or whole-paper closure merely from conditional numeric domains.')
        write(target_path,target)
        print(json.dumps(dict(frozen=True,sha256=sha(target_path.read_bytes()),acceptance_credit=False)));return
    attempt=int(sys.argv[1])
    from raw_history_review import validate
    validate(attempt)
    target=check_target()
    accepted=json.loads((HERE/'RAW_ENTRY_ACCEPTED.json').read_bytes())
    manifest_path=ROOT/accepted['sources_path'];assert sha(manifest_path.read_bytes())==accepted['sources_sha256']
    previous=json.loads(manifest_path.read_bytes());receipt_path=ROOT/accepted['result_path']
    assert sha(receipt_path.read_bytes())==accepted['result_sha256']
    receipt=json.loads(receipt_path.read_bytes())
    assert receipt['status']=='passed_source_bound_types_axioms_imported_kernel' and receipt['kernel']['fresh'] and receipt['kernel']['includes_imports']
    new={p.stem for p in HERE.glob('PaperRawHistory*.lean')}
    sources={};names={};order=[]
    def visit(module):
        if module=='Std' or module in sources:return
        path=HERE/(module+'.lean') if module in new else HERE/previous['sources'][module]['path']
        data=path.read_bytes();digest=sha(data)
        assert data.startswith(b'module\n') and b'@[expose] public section' in data and len(data.splitlines())<=10000
        if module not in new:assert digest==previous['sources'][module]['sha256']
        text=data.decode()
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',text)
        for dep in re.findall(r'^public import (\w+)\s*$',text,re.M):visit(dep)
        namespace=re.findall(r'^namespace ([\w.]+)',text,re.M);assert len(namespace)==1
        names[module]=[namespace[0]+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M)]
        sources[module]={'path':path.relative_to(HERE).as_posix(),'sha256':digest};order.append(module)
    roots=sys.argv[2:] or ['PaperRawHistoryMean']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/rawentryfinal_14/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,
        roots=roots,source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
        task='D3 complete initialized raw-history targets: source-bound diagnostic only.',
        complete_target_path=target_path.relative_to(ROOT).as_posix(),complete_target_sha256=sha(target_path.read_bytes()),
        reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/rawhistory_{attempt:02d}';out.mkdir(exist_ok=False)
    write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',complete_target_sha256=sha(target_path.read_bytes()),
        declarations={m:declarations((HERE/sources[m]['path']).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():z.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=attempt,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))

if __name__=='__main__':main()
