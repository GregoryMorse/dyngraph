"""D4 finite-domain target freeze and source-bound diagnostic inputs.

No Lean acceptance is granted here. The six-attempt limit is fail-closed;
the unchanged canonical driver is required for final acceptance.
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
    from global_domain_review import validate as check_review
    check_review(attempt)

def check_target():
    target=json.loads((HERE/'GLOBAL_DOMAIN_TARGETS.json').read_bytes())
    current=(HERE/'PaperGlobalDomainModel.lean').read_bytes()
    original=(HERE/'evidence/globaldomain_00/PaperGlobalDomainModel.lean').read_bytes()
    assert sha(original)==target['model_sha256']
    if current!=original:
        repair=json.loads((HERE/'GLOBAL_DOMAIN_TAG_MARGIN_REPAIR.json').read_bytes())
        assert current==original.replace(b'  initial+2097152*',b'  2*initial+2097152*')
        assert repair['old_model_sha256']==sha(original) and repair['new_model_sha256']==sha(current)
        assert repair['initial_source_bound_doubled_for_existing_cell_tag']
    for module,headers in target['drafted_semantic_headers'].items():
        assert json.loads(json.dumps(declarations((HERE/(module+'.lean')).read_bytes())))==headers
    for key in ['main_target','polynomial_target']:
        item=target[key];path=HERE/(item['module']+'.lean')
        if path.exists():
            expected=item['header'];name=re.search(r'^theorem (\w+)',expected).group(1)
            assert declarations(path.read_bytes())[name]==('theorem',expected)
    return target

def main():
    require_memory_budget(history=False)
    mode=sys.argv[1]
    if mode=='final':
        attempt=int(sys.argv[2]);validate(attempt);target=check_target()
        from round_hygiene import check_reviewed_attempt
        check_reviewed_attempt('globaldomainfinal',attempt)
        diagnostic=json.loads((HERE/f'evidence/globaldomain_{attempt:02d}/sources.json').read_bytes())
        modules=[m for m in diagnostic['dependency_order'] if m.startswith(('PaperGlobalDomain','PaperFiniteDomain'))]
        assert modules[-1]=='PaperGlobalDomainHistory'
        assert all(sha((HERE/(m+'.lean')).read_bytes())==diagnostic['sources'][m]['sha256'] for m in modules)
        profile=dict(card='globaldomainfinal',prefix='GLOBAL_DOMAIN',new_modules=modules,
            paper_claim_ids=target['paper_claim_ids'],obligation_ids=target['obligation_ids'],
            task='Derive literal Safe for every mathematical raw-history prefix from INITIAL magnitudes and finite API inputs, prove polynomial/explicit linear-bit-width word margins, and compose with actual history correctness and expectation. Initializer domain instantiation and simultaneous model space remain.',
            remaining='D4 initializer input instantiation and simultaneous mathematical space; corrected components; ordinary BFS S05-S07; final S08. Raw-history global legality does not itself close whole expected runtime or whole-paper verification.',
            global_raw_history_numeric_domains_proved=True,initialized_input_domain_instantiation_proved=False,simultaneous_model_space_proved=False,
            global_domain_contract=dict(path='bfs/formal/paper/GLOBAL_DOMAIN_TARGETS.json',sha256=sha((HERE/'GLOBAL_DOMAIN_TARGETS.json').read_bytes())),
            supplemental_dependency_receipts=[dict(path='bfs/formal/paper/RAW_HISTORY_ACCEPTED.json',sha256=sha((HERE/'RAW_HISTORY_ACCEPTED.json').read_bytes()))])
        frozen=dict(card=profile['card'],maximum_submissions_per_unchanged_approach=6,
            global_domain_contract=profile['global_domain_contract'],helper_snapshot_after_successful_diagnostic=attempt,
            algorithm_and_theorem_targets={m:declarations((HERE/(m+'.lean')).read_bytes()) for m in modules},
            first_sources={m:diagnostic['sources'][m] for m in modules})
        for name,value in [('GLOBAL_DOMAIN_PROFILE.json',profile),('GLOBAL_DOMAIN_FROZEN.json',frozen)]:
            path=HERE/name;data=(json.dumps(value,indent=2)+'\n').encode()
            assert not path.exists() or path.read_bytes()==data;path.write_bytes(data)
        print(json.dumps(dict(profile='bfs/formal/paper/GLOBAL_DOMAIN_PROFILE.json',diagnostic_attempt=attempt,acceptance_credit=False)));return
    if mode=='repair-tag-margin':
        path=HERE/'GLOBAL_DOMAIN_TAG_MARGIN_REPAIR.json';assert not path.exists()
        source=HERE/'PaperGlobalDomainModel.lean';before=source.read_bytes()
        assert before==(HERE/'evidence/globaldomain_00/PaperGlobalDomainModel.lean').read_bytes()
        after=before.replace(b'  initial+2097152*',b'  2*initial+2097152*');assert after!=before
        bits=40;H=2**bits-1000000000;n=q=1;N=n+2*q+2
        old_need=H+2097152*(q+1)*(N+2*N*N+2)+n+2*q+2048
        assert old_need<2**bits and 2*(H+18)>=2**bits
        record=dict(reason='Existing sentinel cellCode is twice the slot id. Raw initial counters bounded by H require 2*H in the word margin. The original frozen margin was insufficient; this is a mathematical input-margin repair, not syntax.',
            old_model_sha256=sha(before),new_model_sha256=sha(after),initial_source_bound_doubled_for_existing_cell_tag=True,
            original_frozen_model_preserved=True,main_target_header_unchanged_but_model_meaning_strengthened=True,
            algorithm_encoding_and_cost_unchanged=True,old_main_or_full_domain_acceptance=False,
            arithmetic_witness=dict(bits=bits,H=H,n=n,q=q,old_need=old_need,tagged_slot_plus_margin=2*(H+18)))
        source.write_bytes(after);write(path,record);print(json.dumps(record));return
    if mode=='freeze':
        path=HERE/'GLOBAL_DOMAIN_TARGETS.json';assert not path.exists()
        out=HERE/'evidence/globaldomain_00';out.mkdir(exist_ok=False)
        originals=['PaperGlobalDomainModel','PaperFiniteDomainSource']
        for module in originals:(out/(module+'.lean')).write_bytes((HERE/(module+'.lean')).read_bytes())
        main_header='''theorem safe_from_input {width : Nat} (bits r : Nat) (E : Nat \u2192 Nat \u2192 Bool)
    (V : List Nat) (source : PaperGrowingStored.State Nat) (foot : PaperRawHistoryModel.Footprint)
    (actions : List (PaperGrowingStored.Action Nat)) (H : Nat)
    (counts : PaperGlobalDomainModel.Counters H source) (lengths : PaperGlobalDomainModel.Lengths H foot)
    (labels : \u2200 action,action\u2208actions \u2192 \u2200 v,v\u2208PaperRawEntryModel.vertices action \u2192 PaperMemberWordModel.Vertex bits v)
    (hw : 2*bits+4\u2264width) (hb : 3\u2264bits)
    (room : PaperGlobalDomainModel.need H V.length actions.length<2^bits) :
    PaperRawHistoryModel.Safe width bits foot r E V source actions'''
        polynomial_header='''theorem polynomial (H n q s : Nat) (hs : 2\u2264s) (hH : H\u2264s) (hn : n\u2264s) (hq : q\u2264s) :
    PaperGlobalDomainModel.need H n q\u22642147483648*(s*s*s)'''
        target=dict(schema_version=1,card='globaldomain',existing_D4_item=1,
            paper_claim_ids=['LEX:thm:complexity','LEX:complexity:probability','LEX:extra:mixed_sequences'],
            obligation_ids=['S01.model','S03.maintenance','S04.expectation'],
            entry_receipt='bfs/formal/paper/RAW_HISTORY_ACCEPTED.json',
            entry_receipt_sha256=sha((HERE/'RAW_HISTORY_ACCEPTED.json').read_bytes()),
            model='bfs/formal/paper/PaperGlobalDomainModel.lean',model_sha256=sha((HERE/'PaperGlobalDomainModel.lean').read_bytes()),
            main_target=dict(module='PaperGlobalDomainSafe',header=main_header),
            polynomial_target=dict(module='PaperGlobalDomainWord',header=polynomial_header),
            drafted_semantic_headers={'PaperFiniteDomainSource':declarations((HERE/'PaperFiniteDomainSource.lean').read_bytes())},
            freeze_timing='After eight uncompiled semantic proof drafts, before further helpers and first Lean submission; not before all draft proofs.',
            maximum_submissions_per_unchanged_approach=6,
            no_future_invariant_execution_visit_cost_or_space_assumptions=True,
            entire_D4_or_whole_paper_closed=False)
        write(path,target)
        driver=(HERE/'evidence/raw_history_diagnostic_driver_v1.py').read_bytes()
        before=b"codex-bfs-paper-20261117-s04-rawentry-final-14"
        assert driver.count(before)==1
        (HERE/'evidence/global_domain_diagnostic_driver_v1.py').write_bytes(driver.replace(before,b"codex-bfs-paper-20261117-s04-rawhistory-final-10"))
        operations=(HERE/'raw_history_diagnostics.py').read_text()
        operations=operations.replace('from raw_history_review import validate','from global_domain_prepare import validate')
        operations=operations.replace('rawhistory_', 'globaldomain_').replace('s04-rawhistory-', 's04-globaldomain-')
        operations=operations.replace('raw_history_diagnostic_driver_v1.py','global_domain_diagnostic_driver_v1.py')
        (HERE/'global_domain_diagnostics.py').write_bytes(operations.encode())
        print(json.dumps(dict(frozen=True,sha256=sha(path.read_bytes()),acceptance_credit=False)));return
    attempt=int(mode);validate(attempt);target=check_target()
    accepted=json.loads((HERE/'RAW_HISTORY_ACCEPTED.json').read_bytes())
    previous=json.loads((ROOT/accepted['sources_path']).read_bytes())
    assert sha((ROOT/accepted['sources_path']).read_bytes())==accepted['sources_sha256']
    assert sha((ROOT/accepted['result_path']).read_bytes())==accepted['result_sha256']
    new={p.stem for pattern in ['PaperGlobalDomain*.lean','PaperFiniteDomain*.lean'] for p in HERE.glob(pattern)}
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
        sources[module]=dict(path=path.relative_to(HERE).as_posix(),sha256=digest);order.append(module)
    roots=sys.argv[2:] or ['PaperFiniteDomainSource']
    for root in roots:assert root in new;visit(root)
    launch=json.loads((HERE/'evidence/rawhistoryfinal_10/launch.json').read_bytes())
    manifest=dict(schema_version=1,toolchain='leanprover/lean4:v4.35.0-rc3',dependency_order=order,sources=sources,theorem_names=names,
        roots=roots,source_pairs={},full_expected_runtime_proved=False,whole_paper_verified=False,
        task='D4 global input domains: source-bound compilation diagnostic only.',
        complete_target_path='bfs/formal/paper/GLOBAL_DOMAIN_TARGETS.json',
        complete_target_sha256=sha((HERE/'GLOBAL_DOMAIN_TARGETS.json').read_bytes()),
        reuse_fresh_dependencies=dict(folder=launch['folder'],input_sha256=launch['input_sha256'],result_sha256=accepted['result_sha256']))
    out=HERE/f'evidence/globaldomain_{attempt:02d}';out.mkdir(exist_ok=False)
    write(out/'sources.json',manifest)
    write(out/'draft_targets.json',dict(status='draft_diagnostic_only',complete_target_sha256=manifest['complete_target_sha256'],
        declarations={m:declarations((HERE/sources[m]['path']).read_bytes()) for m in new if m in sources}))
    with zipfile.ZipFile(out/'sources.zip','w',zipfile.ZIP_DEFLATED) as z:
        z.writestr('sources.json',json.dumps(manifest,indent=2)+'\n')
        for module,item in sources.items():z.writestr('source/'+module+'.lean',(HERE/item['path']).read_bytes())
    print(json.dumps(dict(attempt=attempt,modules=len(order),new_theorems=sum(len(names[m]) for m in new if m in names),roots=roots,acceptance_credit=False)))

if __name__=='__main__':main()
