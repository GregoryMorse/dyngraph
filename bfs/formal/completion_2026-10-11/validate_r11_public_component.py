"""Independently reconcile a public-module check and its exact cache lineage."""
from pathlib import Path
from functools import cache
import hashlib, json, re, zipfile
from public_report_index import index_reports

@cache
def validate(h, n):
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from evidence_storage import activate_history
    activate_history()
    root=h.parents[2]; out=h/f'R11_public_component_{n}'
    def read(path): return json.loads(path.read_text(encoding='utf-8-sig'))
    def sha(data): return hashlib.sha256(data).hexdigest()
    spec=read(out/'spec.json'); receipt=read(out/'retrieval.json'); launch=read(out/'launch.json')
    if 'component_review' in spec:
        reviewed=root/spec['component_review']
        assert sha(reviewed.read_bytes())==spec['component_review_sha256']
        review=read(reviewed)
        assert review['new_modules']==spec['new_modules'] and review['new_statements']==spec['new_statements']
        assert not review['limits_changed'] and not review['whole_paper_verified'] and review['new_accepted_proof_credit']==0
    assert sha((out/'sources.zip').read_bytes())==spec['input_archive_sha256']
    assert sha((out/'results.zip').read_bytes())==receipt['sha256']
    assert sha((out/'driver.py').read_bytes())==spec['driver_sha256']==launch['driver_sha256']
    assert read(out/'observation.json')['unit']['MainPID']=='0'
    parent=root/spec['parent_validation']; assert sha(parent.read_bytes())==spec['parent_validation_sha256']
    if 'R11_module_migration_733_full' in parent.parts:
        from validate_r11_module_migration import validate as validate_migration
        previous=validate_migration(h); assert previous==read(parent) and previous['dependency_migration_compilation_passed']
        cached=read(h/'R11_module_migration_733_full/dependency_cache_inventory.json')
        assert not cached['type_and_axiom_metadata_checked']
        migrated=read(h/'R11_module_migration_733_full/manifest.json')
        assert cached['dependency_order']==migrated['dependency_order']==spec['dependency_order']
        assert cached['source_sha256']=={m:p['migrated_sha256'] for m,p in migrated['source_pairs'].items()}
        assert cached['driver_sha256']==spec['cache_driver_sha256']
        assert sha((h/'R11_module_migration_733_full/dependency_cache_inventory.json').read_bytes())==read(h/'R11_module_migration_733_full/cache_inventory_retrieval.json')['sha256']
    else:
        previous_number=int(parent.parent.name.removeprefix('R11_public_component_'))
        assert previous_number<n and validate(h,previous_number)==read(parent)
        cached=read(parent.parent/'component_pass.json')
    assert spec['cache_object_sha256']==cached['object_sha256']
    cache_path=(h/'R11_module_migration_733_full/dependency_cache_inventory.json' if 'R11_module_migration_733_full' in parent.parts else parent.parent/'component_pass.json')
    assert sha(cache_path.read_bytes())==spec['cache_report_sha256']
    assert not spec['full_imported_kernel_invoked'] and spec['inner_kernel_timeout_seconds']==1800
    assert spec['new_accepted_proof_credit']==0 and not spec['whole_paper_verified']
    if 'component_review' in spec:
        assert sha((root/spec['component_review']).read_bytes())==spec['component_review_sha256']
        review=read(root/spec['component_review'])
        assert review['new_modules']==spec['new_modules'] and review['new_statements']==spec['new_statements']
        assert not review['limits_changed'] and not review['whole_paper_verified']
    deps=spec['dependency_order']; new=spec['new_modules']; order=deps+new
    assert len(order)==len(set(order))==len(spec['source_sha256'])
    with zipfile.ZipFile(out/'sources.zip') as inputs,zipfile.ZipFile(out/'results.zip') as results:
        assert inputs.testzip() is None and results.testzip() is None
        assert json.loads(results.read('transport.json'))==spec
        embedded={k:v for k,v in spec.items() if k not in ['input_archive_sha256','driver_sha256']}
        assert json.loads(inputs.read('manifest.json'))==embedded==json.loads(results.read('manifest.json'))
        assert sha(results.read('run_r11_public_component.py'))==spec['driver_sha256']
        report=json.loads(results.read('component_pass.json')); progress=json.loads(results.read('progress.json'))
        assert report['status']=='passed_public_module_component_source_types_axioms_not_final_audit'
        assert progress['stage']=='complete' and progress['status']=='passed'
        assert report['compiled_modules']==new and report['reused_modules']==deps
        assert report['statement_count']==spec['statement_count'] and report['theorem_names']==spec['theorem_names']
        assert report['input_archive_sha256']==spec['input_archive_sha256']
        assert not report['whole_paper_verified'] and not report['full_imported_kernel_invoked'] and report['new_accepted_proof_credit']==0
        assert '4.35.0-rc3,' in report['lean_version'] and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
        assert 0<report['elapsed_seconds']<3600
        for budget in [json.loads(results.read('budget.json')),report['budget']]:
            assert (budget['memory_max_bytes'],budget['swap_max_bytes'],budget['job_timeout_seconds'],budget['source_timeout_seconds'])==(8000000000,0,3600,300)
            assert budget['pids_max']<=512 and budget['active_research_units']==[spec['remote_unit']]
        assert 0<report['budget']['memory_peak_bytes']<=8000000000
        for module in order:
            data=results.read('source/'+module+'.lean'); text=data.decode('utf-8')
            assert data==inputs.read('source/'+module+'.lean') and sha(data)==spec['source_sha256'][module]
            assert text.startswith('module\n') and len(text.splitlines())<=10000
            for suffix in ['.olean','.olean.private','.olean.server']:
                assert module+suffix in report['object_sha256']
                if module in deps: assert report['object_sha256'][module+suffix]==spec['cache_object_sha256'][module+suffix]
            if module in new:
                assert results.read('compile_'+module+'.log')==b''
                parsed=['DynamicLexBFS.'+module+'.'+name for name in re.findall(r'^theorem ([A-Za-z0-9_]+)',text,re.M)]
                assert parsed==spec['theorem_names'][module]
                assert not re.search(r'\b(sorry|admit|native_decide|unsafe|partial|axiom|opaque|run_elab|elab|macro|syntax|implemented_by|extern)\b|debug\.',text)
                assert not re.search(r'set_option\s+(maxRecDepth|maxHeartbeats|maxMemory)',text)
            else: assert 'compile_'+module+'.log' not in results.namelist()
        if spec['component'] in ['hash','stack','framed','lookup_step','guard','lookup_loop','runtime','query','mutation','put','payload','bank_front','unlink_round','depth','descent','resume','unwind','bank_unlink','erase_front','owned_front','input','context_counter','bank_frame','materialized','owned_unlink','protected_unlink','erase_inside','owned_erase','frame_finish','owned_put','dual_transfer','core_body','core_entry','step_dispatch','producer','frame_preparation','ready_frontend','complete_step','initialized_history','constructed_start','costed_start','history_charge','budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
            baseline=(h/'R11_module_migration_733_full/sources.zip' if spec['component']=='hash' else
                      h/('R11_public_component_738/sources.zip' if spec['component']=='stack' else
                         'R11_public_component_741/sources.zip' if spec['component']=='framed' else
                         'R11_public_component_745/sources.zip' if spec['component']=='lookup_step' else
                         'R11_public_component_748/sources.zip' if spec['component']=='guard' else
                         'R11_public_component_751/sources.zip' if spec['component']=='lookup_loop' else
                         'R11_public_component_758/sources.zip' if spec['component']=='runtime' else
                         'R11_public_component_761/sources.zip' if spec['component']=='query' else
                         'R11_public_component_763/sources.zip' if spec['component']=='mutation' else
                         'R11_public_component_770/sources.zip' if spec['component']=='put' else
                         'R11_public_component_775/sources.zip' if spec['component']=='payload' else
                         'R11_public_component_777/sources.zip' if spec['component']=='bank_front' else
                         'R11_public_component_779/sources.zip' if spec['component']=='unlink_round' else
                         'R11_public_component_795/sources.zip' if spec['component']=='depth' else
                         'R11_public_component_797/sources.zip' if spec['component']=='descent' else
                         'R11_public_component_806/sources.zip' if spec['component']=='resume' else
                         'R11_public_component_809/sources.zip' if spec['component']=='unwind' else
                         'R11_public_component_822/sources.zip' if spec['component']=='bank_unlink' else
                         'R11_public_component_827/sources.zip' if spec['component']=='erase_front' else
                         'R11_public_component_832/sources.zip' if spec['component']=='owned_front' else
                         'R11_public_component_836/sources.zip' if spec['component']=='input' else
                         f'R11_public_component_{review["first_source_attempt"]}/sources.zip'))
            with zipfile.ZipFile(baseline) as original:
                for module in new:
                    if spec['component']=='ram_unlink_controller' and module=='WordHashCommonBackendRAMControlLift':
                        assert review['reviewed_module_additions'][module]==978
                        with zipfile.ZipFile(h/'R11_public_component_978/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='ram_unlink_controller' and module=='WordHashCommonBackendRAMUnwindComposition':
                        assert review['reviewed_module_additions'][module]==975
                        with zipfile.ZipFile(h/'R11_public_component_975/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='ram_lookup_loop' and module in review['reviewed_module_additions']:
                        added_attempt=review['reviewed_module_additions'][module]
                        assert (module,added_attempt) in [('WordHashCommonBackendRAMLookupComposition',954),
                            ('WordHashCommonBackendRAMLookupObservation',956),('WordHashCommonBackendRAMLookupSpecialization',959)]
                        with zipfile.ZipFile(h/f'R11_public_component_{added_attempt}/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='step_dispatch' and module=='WordHashCommonBackendCPUCommitResult':
                        with zipfile.ZipFile(h/'R11_public_component_894/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='step_dispatch' and module=='WordHashCommonBackendCPUProtectedRestore':
                        with zipfile.ZipFile(h/'R11_public_component_893/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='core_body' and module=='WordHashCommonBackendCPUOwnedScheduledAfter':
                        with zipfile.ZipFile(h/'R11_public_component_880/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='core_body' and module=='WordHashCommonBackendCPUFlow':
                        with zipfile.ZipFile(h/'R11_public_component_879/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='core_body' and module=='WordHashCommonBackendCPUFiniteBatch':
                        with zipfile.ZipFile(h/'R11_public_component_875/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='lookup_step' and module=='WordHashCommonBackendCPUInstructionSequence':
                        with zipfile.ZipFile(h/'R11_public_component_747/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='lookup_loop' and module in ['WordHashCommonBackendCPUFuelLoop','WordHashCommonBackendCPULookupEquation']:
                        with zipfile.ZipFile(h/'R11_public_component_755/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='lookup_loop' and module=='WordHashCommonBackendCPUFuelLoopRefinement':
                        with zipfile.ZipFile(h/'R11_public_component_757/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='mutation' and module=='WordHashCommonBackendCPUCorePipeline':
                        with zipfile.ZipFile(h/'R11_public_component_764/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='mutation' and module=='WordHashCommonBackendCPUQueryPipeline':
                        with zipfile.ZipFile(h/'R11_public_component_765/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='mutation' and module=='WordHashCommonBackendCPUSequence':
                        with zipfile.ZipFile(h/'R11_public_component_766/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    elif spec['component']=='put' and module=='WordHashCommonBackendCPUBranchSequence':
                        with zipfile.ZipFile(h/'R11_public_component_774/sources.zip') as added:
                            before=added.read('source/'+module+'.lean').decode('utf-8')
                    else: before=original.read('source/'+module+'.lean').decode('utf-8')
                    after=inputs.read('source/'+module+'.lean').decode('utf-8')
                    if spec['component']=='frame_finish' and n>=858 and module=='WordHashCommonBackendCPUOwnedCopiesRuntime':
                        from proof_classification_856 import normalize_frame_parentheses
                        before=normalize_frame_parentheses(before,after,review,(root/spec['candidate_folder']/'REVIEW.json').read_bytes())
                    if spec['component']=='owned_erase' and n>=856 and module=='WordHashCommonBackendCPUOwnedControlErase':
                        from proof_classification_856 import normalize
                        before=normalize(before,after,review,(root/spec['candidate_folder']/'REVIEW.json').read_bytes())
                    if spec['component']=='unlink_round' and module=='WordHashCommonBackendCPUUnlinkAdvance' and n>=793:
                        abbreviation=review['reviewed_charge_abbreviation']
                        assert abbreviation['attempt']==793 and abbreviation['definition']=='charge'
                        assert abbreviation['no_state_runtime_or_cost_body_change'] and not abbreviation['limits_changed']
                        assert after.count('\nabbrev charge ')+after.count('\ndef charge ')==1
                        after=after.replace('\nabbrev charge ','\ndef charge ',1)
                    if spec['component']=='core_body' and n>=871 and module=='WordHashCommonBackendCPUOwnedBatch':
                        if n>=875:
                            from core_batch_extraction_875 import normalize as normalize_batch
                        else:
                            from core_batch_factorization_871 import normalize as normalize_batch
                        before=normalize_batch(before,review)
                        after=normalize_batch(after,review)
                    if spec['component']=='core_body' and n>=879 and module in review['flow_factorization']:
                        from core_flow_factorization_879 import normalize as normalize_flow
                        before=normalize_flow(before,review,module)
                        after=normalize_flow(after,review,module)
                    if spec['component']=='core_body' and n>=876 and module=='WordHashCommonBackendCPUFiniteBatch':
                        from core_batch_extraction_875 import normalize_unused_binder
                        before=normalize_unused_binder(before,review)
                        after=normalize_unused_binder(after,review)
                    if spec['component']=='constructed_start' and n>=914 and module in ['WordHashCommonBackendCPUInitialView','WordHashCommonBackendCPUResidentHistory']:
                        from constructed_start_layout_914 import normalize as normalize_record_layout
                        before=normalize_record_layout(before,after,review,module)
                    if spec['component']=='costed_start' and n>=921 and module=='WordHashCommonBackendCPUCostedStart':
                        from costed_start_layout_921 import normalize as normalize_costed_record
                        before=normalize_costed_record(before,after,review,module)
                    if spec['component']=='ram_preparation':
                        for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                            assert re.findall(datatype,before,re.M|re.S)==re.findall(datatype,after,re.M|re.S)
                    if spec['component']=='ram_producer':
                        from producer_layout_999 import normalize as normalize_producer_parser
                        before=normalize_producer_parser(before,review,module)
                        for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                            assert re.findall(datatype,before,re.M|re.S)==re.findall(datatype,after,re.M|re.S)
                    if spec['component']=='ram_observation':
                        from observation_layout_984 import normalize as normalize_observation_grouping
                        before=normalize_observation_grouping(before,review,module)
                        for datatype in [r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)',r'^abbrev .*?(?=^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']:
                            assert re.findall(datatype,before,re.M|re.S)==re.findall(datatype,after,re.M|re.S)
                    if spec['component']=='ram_unlink_controller' and n>=978 and module=='WordHashCommonBackendRAMUnlinkRounds':
                        from c02_control_lift_refactoring import normalize as normalize_control_lift
                        before=normalize_control_lift(before,after,review,module)
                    if spec['component'] in ['budget_work','controller_branch','ram_lookup_loop','ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
                        header=r'^theorem .*?(?=\s*:=\s*by\b)'
                        assert re.findall(header,before,re.M|re.S)==re.findall(header,after,re.M|re.S)
                    if spec['component']=='ram_lookup_loop':
                        from lookup_loop_layout_951 import normalize as normalize_loop_fields
                        before=normalize_loop_fields(before,review,module)
                        after=normalize_loop_fields(after,review,module)
                        data_header=r'^structure .*?(?=^structure |^def |^theorem |^attribute |^section|^end |\Z)'
                        assert re.findall(data_header,before,re.M|re.S)==re.findall(data_header,after,re.M|re.S)
                    if spec['component'] in ['ram_lookup_factored','ram_unlink_advance','ram_unlink_controller','ram_observation','ram_frame_control','ram_producer','ram_preparation']:
                        data_header=r'^structure .*?(?=^structure |^def |^theorem |^attribute |^section|^end |\Z)'
                        assert re.findall(data_header,before,re.M|re.S)==re.findall(data_header,after,re.M|re.S)
                    for pattern in [r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',r'^theorem .*?(?=\s*:=)']:
                        old=re.findall(pattern,before,re.M|re.S);new_definitions=re.findall(pattern,after,re.M|re.S)
                        if spec['component']=='unwind' and n>=815 and module=='WordHashCommonBackendCPUUnlink' and pattern.startswith('^def '):
                            output=review['reviewed_measurement_output']
                            assert output['attempt']==815 and output['runtime_run_unchanged'] and output['all_cost_expressions_and_theorem_headers_unchanged']
                            old=[d.replace(output['old'],output['new']) if d.startswith('def profile ') else d for d in old]
                            assert sum(d.count(output['new']) for d in new_definitions if d.startswith('def profile '))==1
                        if spec['component']=='unlink_round' and n>=794 and pattern.startswith('^theorem '):
                            expansion=review['reviewed_scalar_statement_expansion']
                            assert expansion['attempt']==794 and expansion['no_new_premise_no_bound_change_no_runtime_change'] and not expansion['limits_changed']
                            if module in expansion['headers']:
                                header=expansion['headers'][module]
                                def expanded(declaration):
                                    return declaration.replace(header['old'],header['new']) if declaration.startswith('theorem '+header['theorem']+' ') else declaration
                                old=[expanded(d) for d in old];new_definitions=[expanded(d) for d in new_definitions]
                                assert sum(d.count(header['new']) for d in new_definitions if d.startswith('theorem '+header['theorem']+' '))==1
                        if spec['component']=='lookup_loop' and module=='WordHashCommonBackendCPULookupLoop' and pattern.startswith('^def '):
                            assert re.findall(r'^def profile .*?(?=\s*:=)',before,re.M|re.S)==re.findall(r'^def profile .*?(?=\s*:=)',after,re.M|re.S)
                            old=[d for d in old if not d.startswith('def profile ')];new_definitions=[d for d in new_definitions if not d.startswith('def profile ')]
                            with zipfile.ZipFile(h/'R11_public_component_755/sources.zip') as factored:
                                start=factored.read('source/'+module+'.lean').decode('utf-8')
                                profile_pattern=r'^def profile .*?(?=^def |^theorem |^attribute |^section|^end |\Z)'
                                assert re.findall(profile_pattern,start,re.M|re.S)==re.findall(profile_pattern,after,re.M|re.S)
                        assert old==new_definitions,module
        names=[name for values in spec['theorem_names'].values() for name in values]
        assert len(names)==len(set(names))==spec['statement_count']
        types=results.read('PublicTypes.log').decode('utf-8'); axioms=results.read('PublicAxioms.log').decode('utf-8')
        type_headers,axiom_rows=index_reports(types,axioms)
        for name in names:
            assert name in type_headers,name
            found=axiom_rows.get(name,[])
            assert len(found)==1 and {a.strip() for a in found[0][0].split(',') if a.strip()}<={'propext','Classical.choice','Quot.sound'}
        for audit in ['PublicTypes','PublicAxioms']:
            data=results.read('source/'+audit+'.lean'); assert data.startswith(b'module\n') and len(data.splitlines())<=10000
    return dict(status='reconciled_public_module_source_types_axioms_not_final_audit',attempt=n,component=spec['component'],
                dependency_modules=len(deps),fresh_modules=len(new),statements=spec['statement_count'],new_statements=spec['new_statements'],
                source_archive_sha256=spec['input_archive_sha256'],results_archive_sha256=receipt['sha256'],
                full_imported_kernel_invoked=False,new_accepted_proof_credit=0,whole_paper_verified=False)

if __name__=='__main__':
    import sys
    h=Path(__file__).resolve().parent
    sys.path.insert(0,str(h.parents[2]/'bfs/formal'))
    from resource_limits import require_memory_budget
    require_memory_budget()
    n=int(sys.argv[1]); value=validate(h,n)
    (h/f'R11_public_component_{n}/validation.json').write_text(json.dumps(value,indent=2)+'\n')
    print(json.dumps(value))
