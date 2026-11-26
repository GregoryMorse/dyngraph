"""Freeze a bounded numbered diagnostic for the complete raw API target.

This is compilation-only preparation, never theorem or paper acceptance.
The full target, original algorithm and OLD-domain spec stay pinned. Each
six-attempt block requires a source-bound strategy review before continuing.
"""
from pathlib import Path
import hashlib,json,re,sys,zipfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget
from round_hygiene import declarations,raw_read

def sha(data):return hashlib.sha256(data).hexdigest()

def main():
    require_memory_budget(history=False)
    if sys.argv[1]=='final':
        attempt=int(sys.argv[2])
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('rawentryfinal',attempt)
        target=json.loads((HERE/'RAW_ENTRY_TARGETS.json').read_bytes())
        diagnostic=json.loads((HERE/f'evidence/rawentry_{attempt:02d}/sources.json').read_bytes())
        modules=[n for n in diagnostic['dependency_order'] if n.startswith('PaperRaw')]
        assert modules[-1]=='PaperRawEntryMean'
        for n in modules:
            assert sha((HERE/(n+'.lean')).read_bytes())==diagnostic['sources'][n]['sha256']
        profile=dict(card='rawentryfinal',prefix='RAW_ENTRY',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
            task='Complete raw API one-step correctness, next-call invariant, returned state and retained-seed expected cost, including explicit/automatic registration and actual guard-selected inert/active edits. Existing D3 deliverable 2, not initialized histories or global space.',
            remaining=target['remaining_after_this_package'],
            prehelper_target_freeze=dict(path='bfs/formal/paper/RAW_ENTRY_TARGETS.json',sha256=sha((HERE/'RAW_ENTRY_TARGETS.json').read_bytes())),
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/'+n,sha256=sha((HERE/n).read_bytes()))
                for n in ['CALL_SCRATCH_ACCEPTED.json','REGISTRATION_BATCH_ACCEPTED.json']])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,
            full_caller_target_frozen_before_helpers=profile['prehelper_target_freeze'],
            helper_snapshot_after_successful_diagnostic=attempt,
            algorithm_and_theorem_targets={n:declarations((HERE/(n+'.lean')).read_bytes()) for n in modules},
            first_sources={n:diagnostic['sources'][n] for n in modules})
        for name,value in [('RAW_ENTRY_PROFILE.json',profile),('RAW_ENTRY_FROZEN.json',frozen)]:
            path=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode()
            assert not path.exists() or path.read_bytes()==data
            path.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/RAW_ENTRY_PROFILE.json',full_target_unchanged=True,diagnostic_attempt=attempt,acceptance_credit=False)))
        return
    attempt=int(sys.argv[1])
    from raw_entry_strategy_review import validate_attempt
    validate_attempt(attempt)
    target_path=HERE/'RAW_ENTRY_TARGETS.json';target=json.loads(target_path.read_bytes())
    for path,key in [('algorithm_source','algorithm_source_sha256'),('old_invariant_and_domain_spec','old_invariant_and_domain_spec_sha256')]:
        original=(HERE/'evidence/rawentry_00'/Path(target[path]).name).read_bytes()
        current=(ROOT/target[path]).read_bytes()
        assert sha(original)==target[key]
        if original!=current:
            repair=json.loads((HERE/('RAW_ENTRY_LAYOUT_REPAIR.json' if path=='algorithm_source' else 'RAW_ENTRY_BINDER_REPAIR.json')).read_bytes())
            if path=='algorithm_source':
                assert repair['whitespace_only'] and repair['all_algorithm_tokens_preserved']
                assert not repair['mathematical_target_or_cost_changed']
                assert b''.join(original.split())==b''.join(current.split())
            else:
                assert repair['alpha_equivalent_specification'] and not repair['mathematical_hypotheses_or_conclusions_changed']
                assert current==re.sub(r'\bgiven\b','value',original.decode()).encode()
            assert repair['old_source_never_elaborated']
            assert original==repair['before_source_utf8'].encode() and current==repair['after_source_utf8'].encode()
            assert sha(original)==repair['original_sha256'] and sha(current)==repair['current_sha256']
            assert sha(raw_read(ROOT/repair['failed_log']))==repair['failed_log_sha256']
    accepted=json.loads((HERE/'CALL_SCRATCH_ACCEPTED.json').read_bytes())
    manifest_path=ROOT/accepted['sources_path'];assert sha(manifest_path.read_bytes())==accepted['sources_sha256']
    previous=json.loads(manifest_path.read_bytes());receipt_path=ROOT/accepted['result_path']
    assert sha(receipt_path.read_bytes())==accepted['result_sha256']
    receipt=json.loads(receipt_path.read_bytes())
    assert receipt['status']=='passed_source_bound_types_axioms_imported_kernel'
    assert receipt['kernel']['fresh'] and receipt['kernel']['includes_imports'] and receipt['kernel']['status']=='passed'
    supplemental=json.loads((HERE/'REGISTRATION_BATCH_ACCEPTED.json').read_bytes())
    extra_path=ROOT/supplemental['sources_path'];extra_result=ROOT/supplemental['result_path']
    assert sha(extra_path.read_bytes())==supplemental['sources_sha256']
    assert sha(extra_result.read_bytes())==supplemental['result_sha256']
    extra=json.loads(extra_path.read_bytes());extra_receipt=json.loads(extra_result.read_bytes())
    assert extra_receipt['status']=='passed_source_bound_types_axioms_imported_kernel'
    assert extra_receipt['kernel']['fresh'] and extra_receipt['kernel']['includes_imports']
    assert extra_receipt['source_sha256']=={m:e['sha256'] for m,e in extra['sources'].items()}
    for module,item in extra['sources'].items():
        assert module not in previous['sources'] or previous['sources'][module]==item
        previous['sources'][module]=item
    new={p.stem for p in HERE.glob('PaperRaw*.lean')}
    sources={};names={};order=[]
    def visit(module):
        if module=='Std' or module in sources:return
        path=HERE/(module+'.lean') if module in new else HERE/previous['sources'][module]['path']
        data=path.read_bytes();digest=sha(data)
        assert data.startswith(b'module\n') and b'@[expose] public section' in data and len(data.splitlines())<=10000
        if module not in new:assert digest==previous['sources'][module]['sha256']
        text=data.decode('utf8')
        assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|implemented_by|extern)\b',text)
        for dep in re.findall(r'^public import (\w+)\s*$',text,re.M):visit(dep)
        namespace=re.findall(r'^namespace ([\w.]+)',text,re.M);assert len(namespace)==1
        names[module]=[namespace[0]+'.'+n for n in re.findall(r'^theorem (\w+)',text,re.M)]
        sources[module]={'path':path.relative_to(HERE).as_posix(),'sha256':digest};order.append(module)
    roots=sys.argv[2:] if len(sys.argv)>2 else ['PaperRawEntryRegistration']
    for root in roots:
        assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/callscratch_04/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,
        theorem_names=names,roots=roots,source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
        task='D3 complete raw API target diagnostics; no complete caller theorem or acceptance credit yet.',
        complete_target_path=target_path.relative_to(ROOT).as_posix(),complete_target_sha256=sha(target_path.read_bytes()),
        reuse_fresh_dependencies={'folder':launch['folder'],'input_sha256':launch['input_sha256'],'result_sha256':accepted['result_sha256']})
    out=HERE/'evidence'/f'rawentry_{attempt:02d}';out.mkdir(exist_ok=False)
    (out/'sources.json').write_bytes((json.dumps(manifest,indent=2)+'\n').encode())
    (out/'draft_targets.json').write_bytes((json.dumps({'status':'draft_diagnostic_only','complete_raw_API_proved':False,
        'complete_target_sha256':sha(target_path.read_bytes()),'declarations':{m:declarations((HERE/sources[m]['path']).read_bytes()) for m in new if m in sources}},indent=2)+'\n').encode())
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as archive:
        archive.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():archive.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps({'modules':len(order),'new_theorems':sum(len(names[m]) for m in new if m in names),'attempt':attempt,
        'roots':roots,'complete_raw_API_proved':False,'full_type_axiom_kernel_acceptance':False}))

if __name__=='__main__':main()
