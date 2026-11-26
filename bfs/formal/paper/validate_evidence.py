"""Reconcile exact proof inputs; close only explicitly matched mathematical claims."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[2]
sys.path.insert(0,str(HERE.parent))
from resource_limits import require_memory_budget


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')


def main():
    require_memory_budget(history=False)
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--attempt',type=int,required=True)
    ap.add_argument('--card',choices=['firsthitjoin','firsthitrow','treecontrol','treeprepare','treestate','treeclients','rowread','rowwords','cachenorm','cachewalk','partitionoutput','verifierfull','verifiercache','verifiermaps','verifierjoin','verifierword','recordjoin','extractionword','recordingword','groupingjoin','groupingword','machineword','certificateword','frontword','outerword','memberword','indexedword','requestcomposition','wordclients','dictionary','linearrows','linearresize','hashmean','allentryfinal','core','pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],default='core')
    ap.add_argument('--record',action='store_true',help='Publish this reconciled component as the current proof progress.')
    args=ap.parse_args()
    out=HERE/'evidence'/f'{"attempt" if args.card=="core" else args.card}_{args.attempt:02d}'
    proof_phase=args.card
    audit_phase='linearresize' if proof_phase in ['linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else proof_phase
    if audit_phase=='allentryfinal':
        assert args.attempt==1
        args.card='allentry'
    if audit_phase in ['hashmean','linearresize']:args.card='allentry'
    result=read(out/'result.json');frozen=read(out/'sources.json');launch=read(out/'launch.json')
    current=read(HERE/'sources.json')
    assert result['status']=='passed_source_bound_types_axioms_imported_kernel'
    assert result['toolchain']==current['toolchain']=='leanprover/lean4:v4.35.0-rc3'
    assert result['driver_sha256']==launch['driver_sha256']
    assert result['source_manifest_sha256']==launch['input_sha256']
    # The remote driver's v1 field named source_manifest_sha256 is the ZIP
    # hash. Preserve that receipt verbatim and name the archive explicitly here.
    assert sha(out/'sources.zip')==launch['input_sha256']
    assert result['source_sha256']=={n:e['sha256'] for n,e in frozen['sources'].items()}
    # Rechecking an older component does not claim coverage of newly added
    # modules. Its exact frozen closure and every source hash must still match.
    assert set(frozen['sources'])<=set(current['sources'])
    for module,entry in frozen['sources'].items():
        assert current['sources'][module]==entry
        assert sha(HERE/entry['path'])==result['source_sha256'][module],module
    for module,pair in frozen['source_pairs'].items():
        old=REPO/pair['original_path']
        assert sha(old)==pair['original_sha256'],module
        source=old.read_bytes().decode('utf-8')
        imports=re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source,re.M)
        body=re.sub(r'^import [A-Za-z0-9_.]+\s*\n','',source,flags=re.M).lstrip('\r\n')
        migrated=('module\n'+''.join('public import '+n+'\n' for n in imports)+
                  '\n@[expose] public section\n\n'+body).encode()
        assert hashlib.sha256(migrated).hexdigest()==pair['migrated_sha256']==result['source_sha256'][module]
    if audit_phase=='allentryfinal':
        review=read(HERE/'ALL_ENTRY_SIX_ATTEMPT_REVIEW.json')
        assert review['maximum_finalization_submissions']==1 and review['changed_physical_lines']==1
        old_manifest=read(REPO/review['last_frozen_manifest_path'])
        assert sha(REPO/review['last_frozen_manifest_path'])==review['last_frozen_manifest_sha256']
        assert sha(REPO/review['terminal_failure_path'])==review['terminal_failure_sha256']
        assert old_manifest['sources'].keys()==frozen['sources'].keys()
        for m,e in old_manifest['sources'].items():
            assert frozen['sources'][m]['sha256']==(review['after_sha256'] if m=='PaperAllEntry' else e['sha256'])
        old_source=read(HERE/'evidence/allentry_06/new_sources.json')['PaperAllEntry']['source'].encode()
        assert hashlib.sha256(old_source).hexdigest()==review['before_sha256']
        assert old_source.count(review['old_line'].encode())==1
        assert old_source.replace(review['old_line'].encode(),review['new_line'].encode())==(HERE/'PaperAllEntry.lean').read_bytes()
    names=[n for m in frozen['dependency_order'] for n in frozen['theorem_names'][m]]
    assert set(names)==set(result['theorem_names'])==set(result['axioms'])
    assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in result['axioms'].values())
    for label,key in [('PaperTypes.log','type_log_sha256'),('PaperAxioms.log','axiom_log_sha256')]:
        assert sha(out/label)==result[key]
    assert sha(out/'kernel.log')==result['kernel']['log_sha256']
    assert result['kernel']['status']=='passed' and result['kernel']['fresh'] and result['kernel']['includes_imports']
    assert set(result['kernel']['covered_modules'])==set(frozen['dependency_order'])|{'PaperTypes','PaperAxioms','PaperAudit'}
    for file in ['PaperTypes.lean','PaperAxioms.lean','PaperAudit.lean']:
        data=(out/file).read_bytes()
        assert data.startswith(b'module\n') and len(data.splitlines())<=10000
    if result.get('audit_driver_version')==2:
        assert proof_phase in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']
        assert sha(HERE/'evidence/request_audit_driver_v2.py')==result['driver_sha256']
        assert result['accepted_cache_reuse_is_import_closed']
        reuse=frozen['reuse_fresh_dependencies']
        assert Path(reuse['folder']).name=='codex-bfs-paper-20261114-s01-wordclients-06'
        previous=HERE/'evidence/wordclients_06'
        assert sha(previous/'result.json')==reuse['result_sha256']
        assert read(previous/'launch.json')['input_sha256']==reuse['input_sha256']
        # Revalidate the exact accepted parent and its original fresh-dependency
        # ancestry through the unchanged v1 checks; this is not a relabeled pass.
        saved=sys.argv
        try:
            sys.argv=[str(Path(__file__)),'--card','wordclients','--attempt','6']
            main()
        finally:
            sys.argv=saved
        parent=read(previous/'result.json');old_source=read(previous/'sources.json')
        expected=[]
        for module in frozen['dependency_order']:
            entry=frozen['sources'][module]
            imports=set(re.findall(r'^public import ([A-Za-z0-9_.]+)\s*$',(HERE/entry['path']).read_text(encoding='utf-8'),re.M))
            if module not in old_source['sources'] or old_source['sources'][module]['sha256']!=entry['sha256'] or not imports<=(set(expected)|{'Std'}):
                continue
            expected.append(module)
            assert result['source_sha256'][module]==parent['source_sha256'][module]
            for suffix in ['.olean','.olean.private','.olean.server']:
                assert result['object_sha256'][module+suffix]==parent['object_sha256'][module+suffix]
        assert result['reused_fresh_dependency_modules']==expected
        assert result['newly_compiled_modules']==[m for m in frozen['dependency_order'] if m not in expected]
        assert result['kernel']['fresh'] and result['kernel']['includes_imports']
        assert 0<int(result['resource_properties']['MemoryMax'])<=8000000000
        assert result['resource_properties']['MemorySwapMax']=='0'
        assert int(result['resource_properties']['TasksMax'])<=512
    else:
        if result['reused_fresh_dependency_modules']:
            assert set(result['reused_fresh_dependency_modules'])==set(frozen['source_pairs'])
            name=Path(result['reused_dependency_source']['folder']).name
            prefix=next((card+'_' for card in ['pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'] if '-'+card+'-' in name),'attempt_')
            previous=HERE/'evidence'/(prefix+name.rsplit('-',1)[1])
            old_source=read(previous/'sources.json');old_progress=read(previous/'progress.json')
            assert read(previous/'launch.json')['input_sha256']==result['reused_dependency_source']['input_sha256']
            for module in result['reused_fresh_dependency_modules']:
                assert module in old_progress['compiled_modules']
                assert old_source['sources'][module]['sha256']==result['source_sha256'][module]
                assert all(module+suffix in result['object_sha256'] for suffix in ['.olean','.olean.private','.olean.server'])
            if args.card in ['ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
                previous_result=read(previous/'result.json')
                assert previous_result['status']=='passed_source_bound_types_axioms_imported_kernel'
                assert previous_result['fresh_source_build']
                for module in result['reused_fresh_dependency_modules']:
                    for suffix in ['.olean','.olean.private','.olean.server']:
                        assert result['object_sha256'][module+suffix]==previous_result['object_sha256'][module+suffix]
    project_modules=[m for m in frozen['dependency_order'] if m not in frozen['source_pairs']]
    new_names=[n for m in project_modules for n in frozen['theorem_names'][m]]
    status=('accepted_concrete_retained_seed_dictionary_means' if audit_phase=='hashmean' else
            'accepted_all_entry_initialized_growing_client_bounds' if args.card=='allentry' else
            'accepted_complete_active_cached_graph_client_bound' if args.card=='activegraph' else
            'accepted_stored_cut_correct_resume_suffix_client_bound' if args.card=='storedcomposition' else
            'accepted_actual_suffix_search_and_reclamation_client_bounds' if args.card=='suffixclients' else
            'accepted_complete_static_recording_and_verifier_client_bounds' if args.card=='recording' else
            'accepted_verifier_surrounding_client_words_and_checked_recoveries' if args.card=='verifier' else
            'accepted_record_machine_projection_and_component_counterexample' if args.card=='interfaces' else
            'accepted_initialized_growing_cached_graph_histories' if args.card=='growing' else
            'accepted_suffix_bounded_actual_cache_repair' if args.card=='cacherepair' else
            'accepted_actual_stored_update_prefix_branch_frame' if args.card=='prefixframe' else
            'accepted_computed_cache_initializer_and_initialized_registration_blocks' if args.card=='cacheinit' else
            'accepted_stored_registration_under_explicit_old_cache_invariant' if args.card=='storedregistration' else
            'accepted_isolated_registration_history_and_member_splice' if args.card=='registration' else
            'accepted_registered_all_cases_and_initialized_fixed_universe_sequences' if args.card=='frontend' else
            'accepted_registered_core_pointer_rank_and_deferred_position_costs' if args.card=='positions' else
            'accepted_registered_core_pointer_and_bounded_rank_words' if args.card=='ranks' else
            'accepted_registered_noninert_core_and_closed_pointer_words' if args.card=='pointers'
            else 'accepted_registered_noninert_core_selected_charge')
    if args.card in ['pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperPointerModel','PaperPointerOps'}<=set(project_modules)
        for name in ['clear_charge_refines','append_charge_refines','erase_charge_refines',
                     'append_correct_words','erase_correct_words','append_terminates','erase_terminates']:
            assert 'DynamicLexBFS.PaperPointerOps.'+name in new_names
        for name in ['run_executes','executes_eq_run','run_words_le_budget','run_frame','touched_length_le_fields']:
            assert 'DynamicLexBFS.PaperPointerModel.'+name in new_names
    if args.card in ['ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperRankOps','PaperRankGraph'}<=set(project_modules)
        for name in ['write_loop_runs','clear_loop_runs','write_runs_eq','clear_runs_eq',
                     'write_refines','clear_refines','replace_refines','replace_runs',
                     'write_words','clear_words','replace_words','replace_correct_words',
                     'replace_frame','scalar_word_bounds']:
            assert 'DynamicLexBFS.PaperRankOps.'+name in new_names
        for name in ['update_rank_same','update_rank_realized']:
            assert 'DynamicLexBFS.PaperRankGraph.'+name in new_names
    if args.card in ['positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperPositionOps','PaperPositionGraph'}<=set(project_modules)
        for name in ['write_loop_runs','clear_loop_runs','write_runs_eq','clear_runs_eq',
                     'write_refines','clear_refines','finish_refines','finish_runs','finish_metrics',
                     'write_loop_within','clear_loop_within','finish_within','positions_within',
                     'finish_frame','within_word_values']:
            assert 'DynamicLexBFS.PaperPositionOps.'+name in new_names
        for name in ['update_position_same','update_position_realized']:
            assert 'DynamicLexBFS.PaperPositionGraph.'+name in new_names
    if args.card in ['frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperReplayAgreement','PaperInertState','PaperFrontend','PaperRegisteredSequence'}<=set(project_modules)
        for name in ['replay_congr','rooted_congr','parents_congr','shortest_congr']:
            assert 'DynamicLexBFS.PaperReplayAgreement.'+name in new_names
        assert 'DynamicLexBFS.PaperInertState.model_transport' in new_names
        for name in ['probe_metrics','probe_self_idle','probe_unselected_idle','probe_backward_idle',
                     'model_positions_bounded','idle_ahead','active_segment','dispatch_independent_order',
                     'dispatch_correct','dispatch_preserves']:
            assert 'DynamicLexBFS.PaperFrontend.'+name in new_names
        for name in ['closed_after','run_exists','run_unique','run_sound','initialized_run']:
            assert 'DynamicLexBFS.PaperRegisteredSequence.'+name in new_names
    if args.card in ['registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperRegistrationHistory','PaperRegisterMembers'}<=set(project_modules)
        for name in ['miss_member','end_refine','end_pop','passive_not_reached','passive_step',
                     'append_end','append_nodes','register_nodes','append_pop','append_refine',
                     'front_append','replay_append','run_branch','initial_append','closed_growth',
                     'canonical_registration']:
            assert 'DynamicLexBFS.PaperRegistrationHistory.'+name in new_names
        for name in ['slot_vertex','model_owner_absent','append_correct','append_owner_frame']:
            assert 'DynamicLexBFS.PaperRegisterMembers.'+name in new_names
    if args.card in ['storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperRegistrationPartition','PaperRegistrationTail','PaperStoredRegistration'}<=set(project_modules)
        for name in ['append_correct','append_as_grow','fringe_grow','nonempty_fringe']:
            assert 'DynamicLexBFS.PaperRegistrationPartition.'+name in new_names
        for name in ['slot_member','read_cell','end_cell','append_interpret','fringe_append_empty','empty_fringe','register_equiv']:
            assert 'DynamicLexBFS.PaperRegistrationTail.'+name in new_names
        for name in ['owner_absent','leaf_model','cell_correct','root_fork','root_correct','register_correct','grow_correct']:
            assert 'DynamicLexBFS.PaperStoredRegistration.'+name in new_names
    if args.card in ['cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperCacheWalk','PaperCacheNormalize','PaperCachedInitialize'}<=set(project_modules)
        for name in ['height_equiv','end_equiv','pop_height','refine_height','passive_run','run_done',
                     'rooted_data','done_shape','some_ending','ending_of_data','root_handle','descend_correct']:
            assert 'DynamicLexBFS.PaperCacheWalk.'+name in new_names
        for name in ['end_context','zero_empty','fresh_empty','zero_correct','normalize_correct']:
            assert 'DynamicLexBFS.PaperCacheNormalize.'+name in new_names
        for name in ['attach_correct','create_correct','registrations_correct','initialized_registrations']:
            assert 'DynamicLexBFS.PaperCachedInitialize.'+name in new_names
    if args.card in ['prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperHeapFrame','PaperCutFrame','PaperBoundaryFrame','PaperResumeFrame'}<=set(project_modules)
        required={
            'PaperHeapFrame':['before_refl','before_trans','low_mono','chronological_low','low_branch',
                              'rep_agree','outside_agree','replacement_before'],
            'PaperCutFrame':['execute_before','pending_before'],
            'PaperBoundaryFrame':['assemble_before','recorded_rebuild_before','correct_before'],
            'PaperResumeFrame':['split_before','pop_before','loop_before','refine_before','advance_before',
                                'finish_before','stored_update_before','order_update_before','circular_raw_before']}
        for module,decls in required.items():
            for name in decls:
                assert 'DynamicLexBFS.'+module+'.'+name in new_names
    if args.card in ['cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert {'PaperCacheEvents','PaperCacheAscent','PaperCachePath','PaperCachedRepair'}<=set(project_modules)
        required={
            'PaperCacheEvents':['later_equiv','later_le_height','low_height','bounded_later','pop_later',
                                'refine_later','passive_later_run','initial_passive','recorded_later',
                                'suffix_length','recorded_end','recorded_root'],
            'PaperCacheAscent':['ascend_all','ascend_correct'],
            'PaperCachePath':['path_last','path_height','path_rep','root_preserved','tip_last','cut_cell_low','align'],
            'PaperCachedRepair':['active_nontrivial','update_correct','update_paper_charge','update_cache_bound']}
        for module,decls in required.items():
            for name in decls:
                assert 'DynamicLexBFS.'+module+'.'+name in new_names
    if args.card in ['growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        required={
            'PaperGraphSupport':['support_closed','support_mono','fresh_isolated','include_subset','include_member',
                                 'include_unique','support_after','changed_endpoints'],
            'PaperEndpointRegistration':['tracked_locations','tracked_correct','ensure_correct','prepare_correct'],
            'PaperCachedFrontend':['active_eq','dispatch_independent_order','dispatch_preserves'],
            'PaperGrowingSequence':['arc_step_correct','step_independent_order','step_independent_universe','step_correct','run_exists',
                                    'run_unique','run_sound','initialized_run','initialized_correct']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            for name in decls:
                assert 'DynamicLexBFS.'+module+'.'+name in new_names
    if args.card in ['interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        assert not frozen['interfaces_base_only']
        required={
            'PaperProjectionMachine':['local_bounds','annotate_correct','collect_correct','root_correct',
                                      'erase_correct','project_same','project_words'],
            'PaperComponentPath':['chain_length','chain_mem','chain_unique','chain_append','chain_snoc',
                'path_closed','path_labels','path_reaches','rooted_path','remaining_suffix',
                'last_successors','last_predecessors','boolean_ext','path_symmetric','first_root_closed',
                'last_unreachable','two_arc_delete','suffix_measure','rebuilt_component','no_uniform_rebuild_bound'],
            'PaperProjection':['projection_correct_words','component_concatenation',
                               'arbitrary_component_order','supplied_valid_order_verifier']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            for name in decls:
                assert 'DynamicLexBFS.'+module+'.'+name in new_names
    if args.card in ['verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        required={
            'PaperVerifierCompare':['build_refines','consume_refines','bag_refines','ordered_refines','compare_refines','compare_correct'],
            'PaperVerifierMaps':['install_refines','keys_refines','agrees_refines','check_refines','installCell_refines'],
            'PaperVerifierCandidate':['prepend_refines','ids_refines','residual_refines','scan_refines','identity_refines',
                                      'populate_refines','validate_refines','convert_refines'],
            'PaperVerifierRecovery':['append_refines','append_requests','gather_refines','gather_requests',
                'fringe_refines','fringe_requests','query_correct_words','query_requests','marks_refines',
                'marks_requests','vertex_refines','vertex_requests','recover_refines','recover_requests','recorded_recoveries'],
            'PaperVerifierSurface':['recorded_refines','finish_refines','same_acceptance',
                                    'acceptance_and_surrounding_budget','checked_recoveries']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            for name in decls:
                assert 'DynamicLexBFS.'+module+'.'+name in new_names
    if args.card in ['recording','suffixclients','storedcomposition','activegraph','allentry']:
        expected_driver='request_audit_driver_v2.py' if proof_phase in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else 'recording_audit_driver_v1.py'
        assert result['driver_sha256']==sha(HERE/'evidence'/expected_driver)
        required={
            'PaperRecordingLinks':['unlink_refines','insert_refines','move_refines','splice_refines'],
            'PaperRecordingCells':['move_refines','erase_refines','insert_refines','prepend_refines','empty_refines',
                                   'transfer_refines','split_refines','insertMany_refines','append_refines'],
            'PaperRecordingFront':['peek_refines','pop_refines','focus_refines'],
            'PaperRecordingGroups':['reverse_refines','push_refines','accumulate_refines','emit_refines','group_refines','collect_refines'],
            'PaperRecordingStep':['fork_refines','replace_refines','certificatePop_refines','machinePop_refines',
                                  'machineSplit_refines','loop_refines','refine_refines','advance_refines'],
            'PaperRecordingSeed':['erase_refines','view_refines','seedRows_refines','view_rows','create_refines'],
            'PaperRecordingRun':['focus_refines','storedAdvance_refines','advance_refines','replay_refines','search_refines'],
            'PaperRecordingExtract':['memberWalk_refines','memberRead_refines','read_refines','extract_refines'],
            'PaperRecordingRecord':['count_refines','measure_refines','record_refines','record_correct_units'],
            'PaperRecordedVerifier':['same_acceptance','correct_client_bound','checked_recoveries']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            for name in decls:assert 'DynamicLexBFS.'+module+'.'+name in new_names
    closures=[]
    if args.card=='cacherepair':
        closures=[dict(id='LEX:extra:cache',theorem='DynamicLexBFS.PaperCachedRepair.update_cache_bound',
            source='bfs/formal/paper/PaperCachedRepair.lean',source_sha256=result['source_sha256']['PaperCachedRepair'],
            conclusion='The actual ascend-before-edit / SAME stored update / descend-after-resume / normalization returns the full new cached graph model and has total walk reads at most 2*remaining(V,pre++[pivot]).length+4.',
            model='Stored parent/birth/child handles and actual procedure read counters; old cached graph invariant and valid graph/adjacency inputs. Initialization is separately derived by PaperCachedInitialize.create_correct.',
            type_log=(out/'PaperTypes.log').relative_to(REPO).as_posix(),type_log_sha256=sha(out/'PaperTypes.log'),
            kernel_result=(out/'result.json').relative_to(REPO).as_posix(),kernel_result_sha256=sha(out/'result.json'),
            exclusions=['Full RAM operation bound','Expected dictionary time','Simultaneous modeled space','Arbitrary growing-history composition'])]
    if args.card=='growing':
        for claim,theorem in [('LEX:thm:correct','initialized_correct'),('LEX:extra:mixed_sequences','initialized_run')]:
            closures.append(dict(id=claim,theorem='DynamicLexBFS.PaperGrowingSequence.'+theorem,
                supporting_theorems=['DynamicLexBFS.PaperGrowingSequence.initialized_run','DynamicLexBFS.PaperGrowingSequence.run_sound','DynamicLexBFS.PaperGrowingSequence.step_correct'],
                source='bfs/formal/paper/PaperGrowingSequence.lean',source_sha256=result['source_sha256']['PaperGrowingSequence'],
                conclusion='Actual computed initialization followed by arbitrary finite registration/insertion/deletion actions has a unique actual execution and every execution has the derived full cached graph model, enlarged tracked universe and graph support.',
                model='Finite directed graph with every arc endpoint in the tracked set; original vertex labels; actual owner/cell/done membership lookup, stored registration and SAME cached active update. Adjacency input laws describe only current graph data; no desired next-state invariant or run is supplied.',
                type_log=(out/'PaperTypes.log').relative_to(REPO).as_posix(),type_log_sha256=sha(out/'PaperTypes.log'),
                kernel_result=(out/'result.json').relative_to(REPO).as_posix(),kernel_result_sha256=sha(out/'result.json'),
                exclusions=['Full RAM operation bound','Expected dictionary time','Simultaneous modeled space','Separate verifier/component/query interface claims']))
    if args.card=='interfaces':
        for claim,theorem,support,conclusion,model in [
            ('LEX:prop:proj','projection_correct_words',
             ['DynamicLexBFS.PaperProjectionMachine.project_same',
              'DynamicLexBFS.PaperProjectionMachine.project_words',
              'DynamicLexBFS.ProjectionCost.recorded_projection',
              'DynamicLexBFS.StarEnumeration.enumeration_correct_cost'],
             'The actual costed annotation/selection/erasure returns the exact implicit slice hierarchy (root, interval membership, ordered nearest-inclusion children), in at most 384 times the input certificate node count fixed-field record operations. The actual rooted-star materialization has exact quadratic output/work.',
             'Shared input-tree references; fixed-size tagged records; bounded scalar, field, constructor, call/return operations. The root form and pop validity are derived from canonical replay equivalence, not supplied as desired output or cost contracts.'),
            ('LEX:lem:undirected','component_concatenation',
             ['DynamicLexBFS.PaperProjection.arbitrary_component_order'],
             'On every finite closed symmetric graph, a classical LexBFS permutation is exactly a concatenation of rooted replay-valid component orders; any component permutation is valid. The empty graph is included.',
             'Boolean adjacency on a finite duplicate-free vertex list; symmetric and closed. Each rooted block covers precisely its reachable component.')]:
            closures.append(dict(id=claim,theorem='DynamicLexBFS.PaperProjection.'+theorem,
                supporting_theorems=support,source='bfs/formal/paper/PaperProjection.lean',
                source_sha256=result['source_sha256']['PaperProjection'],conclusion=conclusion,model=model,
                type_log=(out/'PaperTypes.log').relative_to(REPO).as_posix(),type_log_sha256=sha(out/'PaperTypes.log'),
                kernel_result=(out/'result.json').relative_to(REPO).as_posix(),kernel_result_sha256=sha(out/'result.json'),
                exclusions=['Full dynamic-update RAM and expected-time bound','Full verifier RAM normalization',
                            'Component discovery/rebuilding within the rooted suffix budget','Whole-paper verification']))
    receipt=dict(status=status,card=args.card,audit_phase=audit_phase,attempt=args.attempt,
        model_task='S02.correct / S02.termination' if args.card=='growing' else 'S02.correct / S03.maintenance' if args.card in ['prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'] else 'S02.correct / S02.termination' if args.card in ['registration','storedregistration','cacheinit'] else 'S01.model',claim_ids=frozen['claim_ids'],
        new_theorems=new_names,total_checked_theorems=len(names),
        result_path=(out/'result.json').relative_to(REPO).as_posix(),result_sha256=sha(out/'result.json'),
        source_archive_path=(out/'sources.zip').relative_to(REPO).as_posix(),source_archive_sha256=sha(out/'sources.zip'),
        source_sha256=result['source_sha256'],source_manifest_path=(out/'sources.json').relative_to(REPO).as_posix(),source_manifest_sha256=sha(out/'sources.json'),
        migrated_declarations_have_unchanged_original_bodies=True,
        dependency_compilation_provenance=('All project sources freshly compiled in this attempt; no project objects reused.'
            if result['fresh_source_build'] else
            'New component sources freshly compiled; only unchanged, source-bound dependencies reused after prior successful compilation.'),
        fresh_imported_kernel=True,audit_roots_included=True,
        closed_mathematical_claims=closures,
        remote_hash_field_note='result.source_manifest_sha256 is the input ZIP hash; local source_manifest_sha256 below hashes sources.json.',
        selected_charge_is_complete_RAM_time=False,full_expected_runtime_proved=False,
        closed_pointer_word_model_complete=args.card in ['pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        bounded_rank_word_model_and_graph_instantiation_complete=args.card in ['ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        deferred_position_scalar_request_model_and_graph_instantiation_complete=args.card in ['positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        registered_all_update_entries_verified=args.card in ['frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        initialized_fixed_universe_sequences_verified=args.card in ['frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        canonical_isolated_registration_history_verified=args.card in ['registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        actual_registration_member_splice_verified=args.card in ['registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        stored_registration_step_under_explicit_old_cache_invariant_verified=args.card in ['storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        cache_initialization_verified=args.card in ['cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        initialized_isolated_registration_blocks_verified=args.card in ['cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        active_update_prefix_branch_frame_verified=args.card in ['prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        active_cache_repair_verified=args.card in ['cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],growing_universe_histories_verified=args.card in ['growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        endpoint_registration_verified=args.card in ['growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],cached_registration_composition_verified=args.card in ['growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],
        cache_composition_scope='Full initialized growing-universe mixed arc pipeline; initialized isolated registration blocks are recorded separately.',
        dictionary_internal_time_counted_in_position_scalar_words=False,graph_primitive_costs_complete=False,
        all_update_entries_composed=args.card in ['growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'],model_task_complete=False,whole_paper_verified=False)
    if args.card in ['interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        receipt.update(model_task='S01.model / S02.interfaces',
            record_machine_projection_complete=True,undirected_component_concatenation_verified=True,
            component_rebuilding_suffix_budget_refuted=True,full_verifier_RAM_cost_complete=False,
            corrected_component_discovery_and_rebuilding_accounting_complete=False)
    if args.card=='verifier':
        receipt.update(model_task='S01.model / S02.interfaces / S03.cost',
            new_verifier_declarations=sum(len(frozen['theorem_names'][m]) for m in project_modules if m.startswith('PaperVerifier')),
            complete_verifier_surrounding_word_request_meter_verified=True,
            accepted_candidate_recovery_composition_verified=True,
            recovery_dictionary_requests_proved_zero=True,
            canonical_record_builder_word_request_meter_verified=False,
            dictionary_internal_expected_time_verified=False,
            full_verifier_RAM_cost_complete=False,
            closed_mathematical_claims=[],
            checked_paper_subclauses=[
                dict(claim_id='LEX:prop:verify',clause='Exact acceptance of candidate tree, identities, complete leaf/rest maps (including nulls) and residue multiplicities',
                     theorem='DynamicLexBFS.PaperVerifierSurface.same_acceptance'),
                dict(claim_id='LEX:prop:verify',clause='All work outside canonical graph recording has linear scalar/control/record word and dictionary-request volume under the promised candidate size',
                     theorem='DynamicLexBFS.PaperVerifierSurface.acceptance_and_surrounding_budget',
                     excludes=['Canonical recording work','Dictionary internal time']),
                dict(claim_id='LEX:prop:verify',clause='Acceptance directly supplies correct order, any-time fringe and exact slice hierarchy with complete record-operation recovery bounds; order/fringe request counts are zero',
                     theorem='DynamicLexBFS.PaperVerifierSurface.checked_recoveries')])
    if args.card in ['recording','suffixclients','storedcomposition','activegraph','allentry']:
        receipt.update(model_task='S01.model / S02.interfaces / S03.cost / S03.maintenance',
            new_recording_declarations=sum(len(frozen['theorem_names'][m]) for m in project_modules
                if m.startswith('PaperRecording') or m=='PaperRecordedVerifier'),
            complete_verifier_surrounding_word_request_meter_verified=True,
            accepted_candidate_recovery_composition_verified=True,recovery_dictionary_requests_proved_zero=True,
            canonical_record_builder_word_request_meter_verified=True,
            complete_verifier_client_word_request_meter_verified=True,
            actual_grouping_reversal_and_mass_accounted=True,extraction_counter_normalization_verified=True,
            dictionary_internal_expected_time_verified=False,full_verifier_RAM_cost_complete=False,
            closed_mathematical_claims=[],
            checked_paper_subclauses=[
                dict(claim_id='LEX:prop:verify',clause='Complete recording-plus-candidate verifier has exactly the existing full acceptance semantics',
                     theorem='DynamicLexBFS.PaperRecordedVerifier.same_acceptance'),
                dict(claim_id='LEX:prop:verify',clause='The SAME whole verifier, including actual initialization, named replay, grouping and heap extraction, has linear total word/request-token volume under the promised candidate size',
                     theorem='DynamicLexBFS.PaperRecordedVerifier.correct_client_bound',
                     excludes=['Dictionary internal expected time']),
                dict(claim_id='LEX:prop:verify',clause='Successful acceptance of the full costed verifier directly supplies costed order/fringe/slice recoveries; order/fringe requests are zero',
                     theorem='DynamicLexBFS.PaperRecordedVerifier.checked_recoveries')])
    if args.card in ['suffixclients','storedcomposition','activegraph','allentry']:
        required={
            'PaperLeafReach':['scan_refines','test_refines','peek_charge_positive'],
            'PaperLeafStep':['recordDone_refines','advance_refines','advance_charge_covers_row','advance_normalizes'],
            'PaperLeafFinish':['finish_refines','correct_client_bound'],
            'PaperReclaim':['eraseRoot_refines','clear_refines','clear_correct_client_bound','collapse_refines','view_refines'],
            'PaperCutPreparation':['locate_refines','leaves_refines','pop_charge_positive','drain_refines','collect_refines']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            for name in decls:assert 'DynamicLexBFS.'+module+'.'+name in new_names
        receipt.update(model_task='S03.cost / S03.maintenance',
            new_suffix_client_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            resumed_suffix_complete_client_meter_verified=True,
            reclamation_complete_client_meter_verified=True,
            cut_preparation_complete_client_meter_verified=True,
            whole_dynamic_update_client_composition_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='The actual resumed suffix search returns the correct complete graph execution and joint leaf model with full word/request volume linear in remaining vertices and outgoing/incoming degrees',
                 theorem='DynamicLexBFS.PaperLeafFinish.correct_client_bound',
                 excludes=['Fringe reconstruction and boundary repair before resume','Outer order/auxiliary/growing-update composition','Dictionary internal expected time']),
            dict(claim_id='LEX:extra:reclamation',clause='Actual child-field recursion clears precisely the represented subtree node/cell/done entries with complete client volume at most 512*handles+64',
                 theorem='DynamicLexBFS.PaperReclaim.clear_correct_client_bound'),
            dict(claim_id='LEX:lem:fringe',clause='Actual cut-row collection has identical output and universal full client normalization against its already proved selected counter',
                 theorem='DynamicLexBFS.PaperCutPreparation.collect_refines')]
    if args.card in ['storedcomposition','activegraph','allentry']:
        required={
            'PaperFringeWalk':['walk_refines','batch_refines'],
            'PaperFringeReconstruct':['first_refines','second_refines','pair_refines','reconstruct_refines'],
            'PaperBoundaryRows':['member_refines','seek_refines','get_refines','append_refines','erase_normalizes','edit_refines'],
            'PaperBoundaryLocate':['target_refines','read_refines','locate_refines','slots_refines'],
            'PaperBoundarySplice':['drop_refines','replace_refines'],
            'PaperBoundarySurgery':['fork_refines','row_length','surgery_refines'],
            'PaperBoundaryRebuild':['assemble_refines','insert_positive','insertMany_covers','seed_covers','seed_normalizes','rebuild_refines'],
            'PaperPrefixView':['read_spec','empty_view','mark_spec','finish_represents','lift_volume'],
            'PaperStoredComposition':['reconstruct_refines','prepare_refines','correct_refines','core_refines','update_refines','boundary_correct_client_bound','update_correct_client_bound']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            for name in decls:assert 'DynamicLexBFS.'+module+'.'+name in new_names
        closures=[dict(id='LEX:lem:correction',
            theorem='DynamicLexBFS.PaperStoredComposition.boundary_correct_client_bound',
            supporting_theorems=['DynamicLexBFS.PaperStoredComposition.correct_refines',
                'DynamicLexBFS.PaperBoundaryRows.edit_refines','DynamicLexBFS.BoundaryLists.edit_correct_cost',
                'DynamicLexBFS.MemberLists.insertion_list_correct','DynamicLexBFS.MemberLists.deletion_list_correct',
                'DynamicLexBFS.CellUpdate.corrected_equiv_prefix','DynamicLexBFS.BoundarySeed.recorded_rebuild_correct_cost'],
            source='bfs/formal/paper/PaperStoredComposition.lean',source_sha256=result['source_sha256']['PaperStoredComposition'],
            conclusion='The actual computed stored boundary correction has the joint certificate/partition model, exact amended history and ordered live fringe of the common new-graph partial replay. Structural history equivalence preserves event kind/time, ordered hit/miss children and empty children; only within-cell member permutations are ignored, matching the manuscript set-valued cells. All four displayed rules are the actual costed list edit, with no supplied corrected state.',
            model='Old valid finite rooted order/replay and joint stored certificate/done representation; registered edited head outside the retained prefix, opposite old arc status, actual old suffix/residue enumeration. The theorem derives the old cut membership and the new partial-replay equivalence. No desired output, new invariant, group or total-cost contract is assumed.',
            type_log=(out/'PaperTypes.log').relative_to(REPO).as_posix(),type_log_sha256=sha(out/'PaperTypes.log'),
            kernel_result=(out/'result.json').relative_to(REPO).as_posix(),kernel_result_sha256=sha(out/'result.json'),
            exclusions=['Whole graph operation composition','Dictionary internal expected time','Global finite-word/address convention','Covered simultaneous modeled space'])]
        assert all(name in names for name in closures[0]['supporting_theorems'])
        if args.card in ['activegraph','allentry']:closures=[]
        receipt.update(model_task='S02.correct / S03.cost / S03.maintenance',
            closed_mathematical_claims=closures,
            new_stored_composition_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            stored_certificate_update_client_composition_verified=True,
            actual_fringe_boundary_continuation_composed=True,
            prefix_view_representation_and_request_law_verified=True,
            old_events_and_degrees_eliminated_from_stored_client_bound=True,
            whole_dynamic_update_client_composition_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='The SAME actual stored cut/correct/resume update derives correctness, the full leaf/certificate invariant and certificate size with complete word/plain-request volume linear in the old remaining vertices and their new outgoing/incoming degrees',
                 theorem='DynamicLexBFS.PaperStoredComposition.update_correct_client_bound',
                 excludes=['Outer order/parent/level/child/boundary/cache/registration composition','Dictionary internal expected time','Global finite-word/address convention and covered model workspace']),
            dict(claim_id='LEX:lem:correction',clause='All four actual boundary edits, target discovery, subtree reclamation, row splicing and computed named seeding compose with exact returned-state equality and universal operation normalization',
                 theorem='DynamicLexBFS.PaperBoundaryRebuild.rebuild_refines'),
            dict(claim_id='LEX:thm:complexity',clause='An initially empty marked set over the old indexed position predicate realizes every visited state of the actual continuation; derived read/mark laws justify conservative two-request operation substitution without copying the retained prefix',
                 theorem='DynamicLexBFS.PaperPrefixView.finish_represents')]
    if args.card in ['activegraph','allentry']:
        required={'PaperOuterModel': ['positionWrite_refines', 'positionClear_refines', 'rankWrite_refines', 'rankClear_refines', 'rankReplace_refines', 'lift_volume'], 'PaperActiveRead': ['read_refines', 'options_refines', 'members_refines', 'cell_refines', 'rows_refines', 'partition_refines', 'flatten_refines', 'residue_refines'], 'PaperActiveOrder': ['suffix_refines', 'gather_refines', 'cut_refines', 'append_refines', 'replace_refines'], 'PaperActiveCore': ['order_refines', 'rank_refines', 'order_visited_represents', 'rank_visited_represents'], 'PaperChildIndex': ['readIndex_refines', 'putIndex_refines', 'index_request_counts', 'clear_refines', 'familyAppend_refines', 'familyErase_refines', 'init_refines', 'append_refines', 'erase_refines', 'appendErase_refines', 'eraseAppend_refines'], 'PaperTreeEdits': ['rootEdge_refines', 'parent_refines', 'parent_requests', 'level_view', 'level_refines', 'remove_refines', 'add_refines', 'addNode_refines', 'removeNode_refines', 'prepare_refines', 'reparent_refines', 'assign_refines', 'cleanup_refines'], 'PaperTreeHeads': ['choose_refines', 'scan_refines', 'insert_refines', 'delete_refines', 'run_refines'], 'PaperFirstHit': ['settled_refines', 'step_refines', 'row_refines', 'run_refines', 'run_represents'], 'PaperBucketProgram': ['fill_refines', 'collect_refines', 'build_refines', 'cleanup_refines', 'tail_refines'], 'PaperBoundaryProgram': ['push_refines', 'pop_refines', 'loop_refines', 'restore_refines', 'trim_refines', 'step_refines', 'run_refines'], 'PaperActiveGraph': ['bucket_refines', 'core_refines', 'update_refines', 'visited_represents', 'first_hit_view', 'correct_client_bound'], 'PaperActiveCache': ['ascend_refines', 'descend_refines', 'zero_refines', 'normalize_refines', 'update_refines', 'correct_client_bound']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(model_task='S01.model / S03.cost / S03.maintenance',
            new_active_graph_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            active_graph_client_composition_verified=True,
            active_cached_graph_client_composition_verified=True,
            actual_suffix_residue_enumeration_and_cleanup_computed=True,
            closed_child_pointer_word_clients_reused=True,
            nested_row_and_parent_level_view_laws_verified=True,
            complete_initialization_registration_inert_cost_composition_verified=False,
            whole_dynamic_update_client_composition_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='The SAME active graph update computes its suffix/residue, order/rank replacement, head/first-hit tree edits, bucket deletion stream and boundary repair, deriving the full new graph model and certificate size with complete word/plain-request volume linear in s plus new incoming/outgoing degree mass',
                 theorem='DynamicLexBFS.PaperActiveGraph.correct_client_bound',
                 excludes=['Initialization/registration/inert entry cost composition','Dictionary internal expected time','Global finite-word/address convention and covered model workspace']),
            dict(claim_id='LEX:thm:complexity',clause='The SAME cached active update adds computed pre-cut ascent, post-update descent and normalization, deriving the full new cached graph model with a suffix-sensitive complete client-operation bound',
                 theorem='DynamicLexBFS.PaperActiveCache.correct_client_bound',
                 excludes=['Initialization/registration/inert entry cost composition','Dictionary internal expected time','Global finite-word/address convention and covered model workspace']),
            dict(claim_id='LEX:extra:child_index',clause='The actual nested child-index read and update use exactly two and three plain dictionary requests; fixed-owner circular edits reuse checked closed pointer programs',
                 theorem='DynamicLexBFS.PaperChildIndex.index_request_counts'),
            dict(claim_id='LEX:lem:aux',clause='The actual first-hit loop preserves the marked-set/prefix representation; no visited suffix or desired next state is supplied',
                 theorem='DynamicLexBFS.PaperFirstHit.run_represents')]
    if args.card=='allentry':
        required={'PaperInitialSearch': ['start_refines', 'search_refines'], 'PaperInitialTree': ['initial_refines', 'hit_refines', 'row_refines', 'run_refines', 'create_refines'], 'PaperInitialIndex': ['global_refines', 'order_refines', 'rank_refines', 'circular_refines'], 'PaperInitialization': ['boundary_refines', 'level_refines', 'attach_refines', 'create_refines', 'correct_client_bound'], 'PaperRegistrationProgram': ['member_refines', 'partition_refines', 'cell_refines', 'root_refines', 'register_refines', 'grow_refines', 'ensure_refines', 'prepare_refines', 'grow_correct_client'], 'PaperEntryProgram': ['active_eq', 'dispatch_refines', 'take_prefix', 'idle_bound', 'correct_client_bound'], 'PaperGraphIndex': ['editRow_bound', 'unchanged', 'removed_members', 'editRow_correct', 'edit_correct_bound', 'contains_correct_bound', 'actions_correct_bound'], 'PaperGraphRead': ['cursor_primitives', 'payloads_refines', 'handles_correct', 'row_correct_bound', 'row_inputs', 'edited_inputs'], 'PaperAllEntry': ['arc_refines', 'arc_correct_client', 'step_refines', 'step_independent_order', 'step_correct_client', 'run_exists', 'run_sound_cost', 'initialized_run', 'graph_arc_correct_client', 'step_budget_positive', 'run_length_le_work', 'initialized_joint_run']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(model_task='S01.model / S03.cost / S03.maintenance',
            new_all_entry_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            complete_initialization_registration_inert_cost_composition_verified=True,
            automatic_initializer_complete_client_meter_verified=True,
            stored_registration_and_endpoint_guards_complete_client_meter_verified=True,
            all_entry_client_composition_verified=True,
            initialized_finite_growing_client_executions_verified=True,
            indexed_graph_edit_and_cursor_laws_verified=True,
            indexed_graph_edits_composed_in_finite_client_bound_verified=True,
            whole_dynamic_update_client_composition_verified=True)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='Actual automatic root step, automatic continuation, order/rank construction, discovery tree, boundary construction and cache initialization have exact result refinement, full initial model and linear initial client volume',
                 theorem='DynamicLexBFS.PaperInitialization.correct_client_bound'),
            dict(claim_id='LEX:extra:registration',clause='Both actual stored registration cases have the enlarged-universe joint cached graph model and constant full client work; membership and endpoint preparation execute indexed guards',
                 theorem='DynamicLexBFS.PaperRegistrationProgram.grow_correct_client'),
            dict(claim_id='LEX:lem:noop',clause='Every actually inert dispatch has constant complete guard work',
                 theorem='DynamicLexBFS.PaperEntryProgram.idle_bound'),
            dict(claim_id='LEX:thm:complexity',clause='Actual endpoint preparation and inert/active dispatch compose with the SAME cached active client, preserving the complete graph model with a suffix-sensitive word/request bound',
                 theorem='DynamicLexBFS.PaperAllEntry.arc_correct_client'),
            dict(claim_id='LEX:extra:mixed_sequences',clause='From actual automatic initialization, every finite valid growing stream has an actual client execution with derived final model and total client volume bounded by initial work plus the sum of actual entry/suffix budgets',
                 theorem='DynamicLexBFS.PaperAllEntry.initialized_joint_run',
                 excludes=['Dictionary internal expected time','Global finite-word/address convention','Simultaneous modeled space']),
            dict(claim_id='LEX:thm:complexity',clause='The actual indexed directed-graph edit changes its two endpoint rows, derives both new adjacency relations and has constant client volume',
                 theorem='DynamicLexBFS.PaperGraphIndex.edit_correct_bound'),
            dict(claim_id='LEX:thm:complexity',clause='Actual stored row traversal yields precisely the represented adjacency list with linear degree work; head and next/payload cursor primitives have explicit bounded costs',
                 theorem='DynamicLexBFS.PaperGraphRead.row_correct_bound'),
            dict(claim_id='LEX:thm:complexity',clause='Actual graph row edits and endpoint/dispatch client form one joint returned result with both graph and cached LexBFS models and a complete entry client bound',
                 theorem='DynamicLexBFS.PaperAllEntry.graph_arc_correct_client'),
            dict(claim_id='LEX:thm:complexity',clause='The concrete edited indexed graph derives the exact successor/predecessor membership and uniqueness input laws for the LexBFS client',
                 theorem='DynamicLexBFS.PaperGraphRead.edited_inputs')]
    if audit_phase in ['hashmean','linearresize']:
        required={'PaperHashPermutation': ['mapped_nodup', 'finite_full'], 'PaperHashWords': ['word_value', 'word_self'], 'PaperHashOdd': ['odd_coprime_two', 'odd_coprime_power', 'mod_difference', 'odd_mod_injective', 'odd_product_nonzero', 'odd_mod_perm', 'odd_uniform_sum'], 'PaperHashSums': ['total_zero', 'total_succ', 'total_congr', 'total_add', 'total_constant', 'total_scale', 'total_mono', 'total_split', 'total_periodic', 'total_low', 'total_upper', 'total_window', 'permutation_sum', 'shift_perm', 'total_shift', 'total_odd_affine'], 'PaperHashMultiplyShift': ['power_split', 'multiplier_odd', 'high_value', 'same_bin_close', 'modular_window', 'collision_window'], 'PaperHashDyadic': ['odd_factor', 'bounded_factor', 'full_power', 'seed_power', 'odd_double_mod', 'normalized_product', 'difference_distribution', 'bounded_difference_distribution'], 'PaperHashCount': ['scaled_window_count', 'difference_window_count'], 'PaperHashUniversal': ['collision_count_symm', 'ordered_collision_count', 'collision_count_bound', 'uniform_collision_factor_two'], 'PaperHashBuckets': ['lookup_bucket', 'examined_bound', 'own_zero', 'own_bound', 'bucket_length', 'examined_collisions'], 'PaperHashChain': ['hash_call_range', 'lookup_refines', 'erase_refines', 'get_bound', 'erase_bound', 'put_bound', 'drop_filter', 'get_correct', 'erase_correct', 'put_correct', 'step_correct', 'step_bound'], 'PaperHashMean': ['seedAt_eq', 'pair_mean', 'collisions_mean', 'bucket_mean', 'step_mean'], 'PaperHashHistory': ['drop_subset', 'drop_absent', 'drop_unique', 'after_wellFormed', 'run_correct', 'answers_seed_independent', 'run_mean', 'empty_model', 'from_empty_mean', 'clear_frame', 'clear_correct', 'clear_bound', 'create_model', 'create_bound', 'initialized_correct_mean']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        extraction=read(HERE/'HASH_MATH_EXTRACTION.json')
        assert not extraction['originals_modified'] and not extraction['old_verification_receipts_relabelled']
        for item in extraction['sources']:
            assert sha(REPO/item['original'])==item['original_sha256']
            assert sha(REPO/item['extracted'])==item['extracted_sha256']
        receipt.update(card='hashmean',model_task='S01.model / S04.expectation',
            new_hash_mean_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            pure_hash_math_extraction_verified=True,concrete_multiply_shift_collision_law_verified=True,
            concrete_chained_dictionary_semantics_and_complete_word_meter_verified=True,
            fixed_capacity_actual_request_mean_verified=True,
            retained_seed_actual_history_mean_verified=True,semantic_replies_seed_independent_verified=True,
            initial_head_array_clearing_paid_verified=True,
            dynamic_resize_probability_and_cost_instantiated=False,
            full_paper_client_dictionary_trace_instantiated=False,
            dictionary_internal_expected_time_verified=False,full_expected_runtime_proved=False,
            hash_math_extraction_path='bfs/formal/paper/HASH_MATH_EXTRACTION.json',
            hash_math_extraction_sha256=sha(HERE/'HASH_MATH_EXTRACTION.json'),
            dictionary_mean_domain='One uniform odd multiply-shift seed retained across a fixed word-key read/edit stream; duplicate-free word-bounded semantic records and explicit computed live-count <= fixed capacity. Uniform expectation is not conditioned on seed-revealing timing. Initial head clearing is charged separately and then composed. Dynamic resize and full-paper trace/word encoding remain open.')
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:complexity:probability',clause='The concrete finite-word odd multiply-shift family has a factor-two uniform pair collision count; no universal-family or cost law is a caller contract',
                 theorem='DynamicLexBFS.PaperHashUniversal.uniform_collision_factor_two'),
            dict(claim_id='LEX:complexity:probability',clause='Actual chained get/put/erase derives the new dictionary model and exact semantic reply while charging every selected-chain walk',
                 theorem='DynamicLexBFS.PaperHashChain.step_correct'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME actual concrete request has full word-cost uniform mean at most 4096 on the bounded-load word-key domain',
                 theorem='DynamicLexBFS.PaperHashMean.step_mean'),
            dict(claim_id='LEX:complexity:probability',clause='Actual dictionary histories derive their final representation and word/key uniqueness invariants',
                 theorem='DynamicLexBFS.PaperHashHistory.run_correct'),
            dict(claim_id='LEX:complexity:probability',clause='Actual dictionary replies agree across hidden seeds representing the same semantic records',
                 theorem='DynamicLexBFS.PaperHashHistory.answers_seed_independent'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME fixed-capacity dictionary history retains ONE uniform seed and has complete finite-history mean at most 8192*(requests+1)',
                 theorem='DynamicLexBFS.PaperHashHistory.run_mean',
                 excludes=['Head-array initialization','Dynamic resize scheduling','Full-paper word/trace instantiation']),
            dict(claim_id='LEX:complexity:probability',clause='Actual initial head clearing and the SAME retained-seed history compose into correct final dictionary semantics and mean at most 16384*(capacity+requests+1)',
                 theorem='DynamicLexBFS.PaperHashHistory.initialized_correct_mean',
                 excludes=['Dynamic resize scheduling','Full-paper word/trace instantiation','Global word/address ranges and peak model space'])]
    if audit_phase=='linearresize':
        required={'PaperAffineHash': ['mean_add', 'mean_constant', 'mean_scale', 'mean_mono', 'prefix_range', 'prefix_succ', 'quotient_count', 'fixed_multiplier_bucket', 'fixed_bucket', 'mass_mean', 'mass_bounded_mean', 'affine_collision_window', 'pair_mean_ordered', 'pair_mean'], 'PaperLinearCursor': ['capacity_positive', 'valid_grow', 'capacity_grow', 'valid_shrink', 'capacity_shrink', 'grow_shrink', 'route_range', 'grow_route', 'pivot_bucket', 'shrink_bits'], 'PaperBucketRows': ['filter_nil', 'merge_left', 'merge_right', 'filter_equal', 'split_left', 'split_right', 'split_other', 'split_empty', 'outside_empty', 'split_rows', 'merge_filter', 'merge_rows'], 'PaperLinearResize': ['grow_route_eq', 'partition_refines', 'partition_bound', 'partition_length', 'split_bound', 'split_correct', 'append_refines', 'merge_bound', 'merge_correct', 'pivot_length', 'split_mean', 'merge_length', 'merge_mean'], 'PaperLinearPolicy': ['choose_valid', 'choose_capacity', 'post_load', 'chosen_load', 'repair_correct', 'repair_mean', 'head_slots', 'local_word_ranges', 'repair_word_domain_mean', 'split_frame', 'merge_frame', 'split_chain_records']}
        assert set(required)<=set(project_modules)
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='linearresize',status='accepted_local_linear_hash_resize_correctness_and_means',
            model_task='S01.model / S04.expectation / local S04.space dependency',
            supporting_hash_mean_declarations=receipt['new_hash_mean_declarations'],
            new_linear_resize_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            concrete_affine_hash_pair_and_fixed_bucket_laws_verified=True,
            constant_control_bidirectional_cursor_and_local_routing_verified=True,
            actual_one_bucket_split_merge_representation_and_full_words_verified=True,
            numeric_one_change_capacity_and_load_policy_derived=True,
            per_resize_expected_constant_verified=True,
            split_chain_transient_records_bound_verified=True,
            local_resize_word_address_domain_verified=True,
            actual_dictionary_request_resize_composition_verified=False,
            affine_dictionary_request_history_verified=False,
            supporting_fixed_capacity_history_family='The earlier PaperHashHistory result uses the odd-multiplier-only, fixed-capacity dictionary. It is supporting evidence, not a retained-seed history theorem for the new affine dynamic dictionary.',
            dynamic_resize_probability_and_cost_instantiated=False,
            full_paper_client_dictionary_trace_instantiated=False,
            dictionary_internal_expected_time_verified=False,full_expected_runtime_proved=False,
            local_resize_domain='One uniform odd multiplier and word offset, retained independently of the logical stream; valid old cursor with bits+2<=word width; post-request rows represented under that old cursor; new count equals semantic entry count and differs from the old count by at most one. Capacity=max(1,old count) is the OLD representation invariant. The computed cursor and actual repair derive their new rows, capacity, bounded load and full per-resize mean. Full request composition and complete space remain open.')
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:complexity:probability', 'clause': 'Uniform word-offset affine hashing has an exact uniform fixed-bucket count; the selected resize head does not inherit an unjustified law from pair universality', 'theorem': 'DynamicLexBFS.PaperAffineHash.fixed_bucket'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The same concrete affine hash family derives the factor-two pair collision bound', 'theorem': 'DynamicLexBFS.PaperAffineHash.pair_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual constant-control linear-hash cursor advance changes only the next parent bucket into its two children', 'theorem': 'DynamicLexBFS.PaperLinearCursor.grow_route'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual one-bucket split preserves the unordered row representation under the computed grown cursor', 'theorem': 'DynamicLexBFS.PaperLinearResize.split_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual reverse merge preserves the unordered row representation under the computed shrunk cursor', 'theorem': 'DynamicLexBFS.PaperLinearResize.merge_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The numeric one-change policy derives capacity=max(1,new count); it does not assume a load-maintained next cursor', 'theorem': 'DynamicLexBFS.PaperLinearPolicy.choose_capacity'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'On the explicit bounded-word record domain, the SAME local repair preserves bounded fields and has full per-resize uniform mean at most 4096, including hash/scalar work, chain scans/copies and head edits', 'theorem': 'DynamicLexBFS.PaperLinearPolicy.repair_word_domain_mean', 'excludes': ['Composition with actual get/put/erase and derived live counts', 'Full-paper encoded request instantiation', 'Global word/address ranges and complete modeled peak space']}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The actual split retains at most twice the total semantic entry count in old and newly reconstructed bucket chains', 'theorem': 'DynamicLexBFS.PaperLinearPolicy.split_chain_records'}]
    if audit_phase=='linearresize':
        receipt['checked_paper_subclauses'].append(dict(claim_id='LEX:thm:complexity',
            clause='The numeric local policy derives bounded old/new counters and all touched child-head addresses under its explicit bit-width domain',
            theorem='DynamicLexBFS.PaperLinearPolicy.local_word_ranges'))
    if proof_phase in ['linearrows','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        review=read(HERE/'LINEAR_RESIZE_SIX_ATTEMPT_REVIEW.json')
        assert review['submissions']==6 and not review['exit_achieved'] and review['next_card']=='linearrows'
        assert review['maximum_submissions']==6 and 1<=args.attempt<=6
        assert not review['algorithm_changes_permitted'] and not review['statement_weakening_permitted']
        assert sha(REPO/review['last_frozen_manifest_path'])==review['last_frozen_manifest_sha256']
        assert sha(REPO/review['terminal_failure_path'])==review['terminal_failure_sha256']
        for module,original in review['original_program_definition_sha256'].items():
            source=(HERE/(module+'.lean')).read_text(encoding='utf-8')
            decls=list(re.finditer(r'^(def|structure|theorem) (\w+)',source,re.M))
            definitions={};statements={}
            for i,m in enumerate(decls):
                body=source[m.start():decls[i+1].start() if i+1<len(decls) else source.index('\nend DynamicLexBFS.')]
                if m[1]=='theorem':statements[m[2]]=__import__('hashlib').sha256(body.split(':=',1)[0].encode()).hexdigest()
                else:definitions[m[2]]=__import__('hashlib').sha256(body.rstrip().encode()).hexdigest()
            assert definitions==original,(module,'program changed')
            assert all(statements[name]==h for name,h in review['original_theorem_statement_sha256'][module].items()),(module,'statement changed')
        receipt.update(proof_phase=proof_phase,six_attempt_review_path='bfs/formal/paper/LINEAR_RESIZE_SIX_ATTEMPT_REVIEW.json',
            six_attempt_review_sha256=sha(HERE/'LINEAR_RESIZE_SIX_ATTEMPT_REVIEW.json'),
            original_programs_and_theorem_statements_unchanged_after_strategy_review=True)
    if proof_phase in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRowLookup': ['none_iff', 'some_mem', 'of_mem', 'permutation', 'filter_unique', 'rows_lookup'], 'PaperRowCounter': ['erase_absent', 'erase_count', 'count_correct', 'count_one', 'after_one'], 'PaperRowUpdate': ['erase_rows', 'put_rows'], 'PaperAffineQuery': ['route_coarse', 'collision_mean', 'coarse_mean', 'filter_length', 'row_mean'], 'PaperLinearRequest': ['table_refines', 'counter_refines', 'request_rows', 'request_count', 'request_answer', 'request_bound'], 'PaperLinearDictionary': ['step_correct', 'room_bits', 'request_mean', 'step_mean', 'replies_seed_independent'], 'PaperLinearHistory': ['safe_final', 'loop_correct', 'loop_cursor', 'loop_mean', 'create_correct', 'initialized_correct_mean', 'initialized_controls_independent']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='dictionary',status='accepted_actual_dynamic_dictionary_initialized_retained_seed_means',
            new_dictionary_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            unordered_rows_actual_lookup_reply_verified=True,
            actual_request_counter_and_post_rows_derived=True,
            actual_dictionary_request_resize_composition_verified=True,
            concrete_dynamic_dictionary_operation_law_verified=True,
            affine_dictionary_request_history_verified=True,
            dynamic_resize_probability_and_cost_instantiated=True,
            semantic_reply_counter_and_cursor_seed_independence_verified=True,
            actual_tail_iterative_initialized_dictionary_history_verified=True,
            history_retains_runtime_answer_or_state_log=False,
            full_paper_client_dictionary_trace_instantiated=False,
            dictionary_internal_expected_time_verified=False,
            dictionary_internal_expected_time_field_scope='This legacy field means instantiation in the full paper clients. The standalone concrete dynamic dictionary operation/history law is now checked; the full LexBFS/verifier encoded request lift is not.',
            full_paper_word_and_address_ranges_verified=False,whole_algorithm_peak_space_verified=False,
            full_expected_runtime_proved=False,whole_paper_verified=False,
            affine_dynamic_dictionary_domain='Word-key actions and unique word-bounded records; valid old cursor, exact old count and capacity=max(1,count). Actual probe responses derive changed counts and post-request rows, which the SAME repair consumes. Initialization derives the old invariant. Histories have width>=2 and every computed semantic count<2^(width-2), a numeric finite-word domain rather than a load/cost or next-state contract. One uniform multiplier/offset pair is retained; the semantic stream is independent of hidden seed/timing and costs use an unconditioned uniform mean. Global full-client encoding and whole-algorithm space remain open.')
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:complexity:probability', 'clause': 'Actual selected-chain lookup has the unique semantic dictionary reply despite arbitrary row permutations', 'theorem': 'DynamicLexBFS.PaperRowLookup.rows_lookup'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The actual presence/absence response gives the exact new semantic count without a global length scan', 'theorem': 'DynamicLexBFS.PaperRowCounter.count_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The executed get/put/erase derives its returned live counter from its actual selected-chain probe', 'theorem': 'DynamicLexBFS.PaperLinearRequest.request_count'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual linear-route query chains have uniform mean length at most five from the concrete pair law and coarse load', 'theorem': 'DynamicLexBFS.PaperAffineQuery.row_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME actual request-plus-resize derives all rows, capacity, count, word-field invariants, cursor and reply', 'theorem': 'DynamicLexBFS.PaperLinearDictionary.step_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual dynamic dictionary step has full per-request uniform word mean at most 65536; resizing is not an amortized whole-table rebuild', 'theorem': 'DynamicLexBFS.PaperLinearDictionary.step_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual tail-iterative histories compose costs under ONE retained affine seed without independent per-request costs', 'theorem': 'DynamicLexBFS.PaperLinearHistory.loop_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual one-head initialization and dynamic dictionary history derive the complete final model and mean at most 262144*(requests+1) on the explicit finite-word numeric domain', 'theorem': 'DynamicLexBFS.PaperLinearHistory.initialized_correct_mean', 'excludes': ['Full LexBFS/verifier encoded request execution', 'Instantiation of global finite words/addresses', 'Whole-algorithm simultaneous modeled space']}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The actual initialized history derives seed-independent counters and cursor schedules', 'theorem': 'DynamicLexBFS.PaperLinearHistory.initialized_controls_independent'}]
    if proof_phase in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        receipt.update(model_task='S01.model / S04.expectation: actual dynamic dictionary requests and initialized retained-seed histories',
            supporting_fixed_capacity_mean_domain=receipt['dictionary_mean_domain'],
            dictionary_mean_domain=receipt['affine_dynamic_dictionary_domain'],
            supporting_local_resize_theorem_domain=receipt['local_resize_domain'],
            local_resize_domain='The supporting local-resize theorem takes post-request rows and an exact changed count under the old cursor. The new actual dictionary step now DERIVES both from its executed probes/edits and composes the SAME repair. Full-paper encoded clients and whole-algorithm space remain open.')
    if proof_phase in ['wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperWordKeys': ['join_low','join_high','join_injective','pack_injective','pack_eq_iff','pack_tag_ne','join_bound','pack_bound','key_value'],
            'PaperWordStore': ['lookup_erase','lookup_put','after_lookup','update_other','edit_lookup'],
            'PaperDictionarySegment': ['safe_margin','final_append','safe_append','correct_mean','initialized_segment'],
            'PaperChildWordModel': ['put_rep','init_rep','empty_owner'],
            'PaperChildWordProgram': ['request_allowances','read_correct','put_correct','init_lookup','initialize_correct'],
            'PaperChildWordCost': ['execute_mean','clients_mean','initialize_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='wordclients',status='accepted_finite_child_dictionary_clients_and_retained_seed_segments',
            model_task='S01.model / S04.expectation: finite child-index surface and actual retained-seed update segments',
            new_word_client_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            bounded_tagged_child_key_range_and_injectivity_verified=True,
            actual_child_read_write_dictionary_refinement_verified=True,
            actual_empty_owner_initialization_dictionary_refinement_verified=True,
            child_dictionary_request_allowances_verified=True,
            numeric_request_margin_derives_segment_safety_verified=True,
            actual_initialized_prior_state_same_seed_segment_verified=True,
            child_client_full_word_means_verified=True,
            full_paper_client_dictionary_trace_instantiated=False,
            full_paper_word_and_address_ranges_verified=False,whole_algorithm_peak_space_verified=False,
            full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='Bounded tagged field/owner/slot keys are injective and fit the stated word width; packing uses two shifts/adds',theorem='DynamicLexBFS.PaperWordKeys.pack_bound'),
            dict(claim_id='LEX:extra:child_index',clause='Actual concrete get returns the source child-index result and preserves its represented surface',theorem='DynamicLexBFS.PaperChildWordProgram.read_correct'),
            dict(claim_id='LEX:extra:child_index',clause='Actual concrete get/edit requests fit the source two/three-request allowances without function-valued payloads',theorem='DynamicLexBFS.PaperChildWordProgram.request_allowances'),
            dict(claim_id='LEX:extra:child_index',clause='Actual concrete edit derives the source indexed-write surface and frames the other fields',theorem='DynamicLexBFS.PaperChildWordProgram.put_correct'),
            dict(claim_id='LEX:extra:child_index',clause='Actual two-request owner initialization derives its source surface under the old empty-row precondition',theorem='DynamicLexBFS.PaperChildWordProgram.initialize_correct'),
            dict(claim_id='LEX:extra:child_index',clause='The existing ownership invariant derives the empty old row required for constant owner initialization',theorem='DynamicLexBFS.PaperChildWordModel.empty_owner'),
            dict(claim_id='LEX:complexity:probability',clause='A numeric old-record count plus segment length margin derives all intermediate finite-word safety conditions',theorem='DynamicLexBFS.PaperDictionarySegment.safe_margin'),
            dict(claim_id='LEX:complexity:probability',clause='The actual state after an initialized prefix, with the SAME retained seed and zero ghost cost, has segment mean O(segment requests+1)',theorem='DynamicLexBFS.PaperDictionarySegment.initialized_segment'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME concrete child read/write programs have full mean at most 131072 word operations',theorem='DynamicLexBFS.PaperChildWordCost.clients_mean'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME concrete empty-owner program has full mean at most 1048576 word operations',theorem='DynamicLexBFS.PaperChildWordCost.initialize_mean')]
    if proof_phase in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRequestProgram':['meaning_wellFormed'],
            'PaperRequestCorrect':['next_margin','loop_correct','replies_and_control_independent'],
            'PaperRequestMean':['loop_mean','correct_mean','initialized_segment'],
            'PaperPositionWordModel':['edit_rep','edit_frame'],
            'PaperPositionWordProgram':['clears_meaning','writes_meaning','finish_meaning','clears_frame','writes_frame','other_field_frame','correct_mean'],
            'PaperPositionWordGraph':['actual_update_position']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='requestcomposition',status='accepted_reply_driven_client_composition_and_actual_position_expectation',
            model_task='S01.model / S04.expectation: actual reply-driven clients and the SAME deferred graph position stage',
            new_request_composition_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            reply_driven_concrete_client_refinement_and_termination_verified=True,
            actual_reply_branch_and_cursor_seed_independence_verified=True,
            reply_driven_retained_seed_full_word_mean_verified=True,
            actual_initialized_prefix_reply_driven_segment_verified=True,
            exact_source_deferred_position_words_and_requests_verified=True,
            concrete_position_edit_refinement_and_other_field_frames_verified=True,
            actual_graph_position_stage_suffix_expected_bound_verified=True,
            accepted_cache_reuse_import_closed_and_hash_bound=True,
            full_paper_client_dictionary_trace_instantiated=False,
            full_paper_word_and_address_ranges_verified=False,whole_algorithm_peak_space_verified=False,
            full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:complexity:probability',clause='The SAME concrete dictionary client follows actual replies and derives final semantics, representation, cursor and termination; no desired trace or next state is an input',theorem='DynamicLexBFS.PaperRequestCorrect.loop_correct'),
            dict(claim_id='LEX:complexity:probability',clause='Actual reply-dependent sequencing retains ONE seed and derives full word mean from computed scalar/request work without independent call costs',theorem='DynamicLexBFS.PaperRequestMean.loop_mean'),
            dict(claim_id='LEX:complexity:probability',clause='The actual initialized prefix supplies the represented state and common cursor for a SAME-seed reply-driven segment, with only its ghost meter reset',theorem='DynamicLexBFS.PaperRequestMean.initialized_segment'),
            dict(claim_id='LEX:thm:complexity',clause='Deferred position writes and clears have exact source-field refinement and the exact previously checked source scalar/request counts',theorem='DynamicLexBFS.PaperPositionWordProgram.finish_meaning'),
            dict(claim_id='LEX:thm:complexity',clause='The concrete position program preserves all bounded fields with tags other than its own',theorem='DynamicLexBFS.PaperPositionWordProgram.other_field_frame'),
            dict(claim_id='LEX:thm:complexity',clause='The SAME actual graph-update position stage has the derived new position field and O(s+1) complete expected word cost on its explicit numeric word domain; suffix membership and visit counts come from the joint invariant',theorem='DynamicLexBFS.PaperPositionWordGraph.actual_update_position')]
    if proof_phase in ['indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRequestBind':['meaning_charge','meaning_bind'],
            'PaperIndexedWordModel':['tag_bound','tag_injective','field_set','empty_rep','empty_closed','set_closed','key_value','read_value','put_rep','put_frame','word_domain'],
            'PaperIndexedWordProgram':['read_meaning','unlink_meaning','insert_meaning','unlink_rep','insert_rep'],
            'PaperIndexedWordCompose':['unlink_correct','insert_correct','move_correct','splice_correct'],
            'PaperIndexedWordTransport':['transport_write','unlink_transport','insert_transport','move_transport','decode_encode','encode_decode','encode_bound','member_empty'],
            'PaperIndexedWordCost':['source_bounds','program_correct','correct_mean','source_transport','member_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='indexedword',status='accepted_shared_indexed_list_word_refinement_and_expected_bounds',
            model_task='S01.model / S04.expectation: actual indexed unlink/insert/move/splice and natural/sum-address heaps',
            new_indexed_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            request_bind_exact_semantics_and_meters_verified=True,
            canonical_self_or_sentinel_pointer_default_representation_verified=True,
            empty_initialization_and_edit_numeric_pointer_closure_verified=True,
            indexed_pointer_read_write_refinement_and_frames_verified=True,
            actual_four_indexed_edits_and_exact_source_meters_verified=True,
            concrete_sum_address_codec_and_source_transport_verified=True,
            actual_indexed_edits_retained_seed_full_word_means_verified=True,
            all_indexed_temporary_and_key_word_ranges_derived_locally=True,
            full_paper_client_dictionary_trace_instantiated=False,
            full_paper_word_and_address_ranges_verified=False,whole_algorithm_peak_space_verified=False,
            full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:complexity:probability',clause='Request-program sequencing preserves exact answers, final semantic state/cursor, scalar work and request counts',theorem='DynamicLexBFS.PaperRequestBind.meaning_bind'),
            dict(claim_id='LEX:thm:complexity',clause='Canonical pointer writes implement actual indexed field edits; absent entries match either source self-link or fixed-sentinel defaults',theorem='DynamicLexBFS.PaperIndexedWordModel.put_rep'),
            dict(claim_id='LEX:thm:complexity',clause='Actual indexed writes preserve untouched dictionary keys',theorem='DynamicLexBFS.PaperIndexedWordModel.put_frame'),
            dict(claim_id='LEX:thm:complexity',clause='Numeric closure and bounded old fields derive packed key, pointer and sentinel word ranges without a next-state or cost premise',theorem='DynamicLexBFS.PaperIndexedWordModel.word_domain'),
            dict(claim_id='LEX:thm:complexity',clause='The SAME concrete unlink/insert/move/splice program derives the actual source heap, numeric closure and exact source scalar/request meters, including aliases',theorem='DynamicLexBFS.PaperIndexedWordCost.program_correct'),
            dict(claim_id='LEX:complexity:probability',clause='All four SAME indexed edit programs have complete retained-seed uniform word mean at most 4194304 on the explicit numeric word/record domain',theorem='DynamicLexBFS.PaperIndexedWordCost.correct_mean'),
            dict(claim_id='LEX:thm:complexity',clause='The concrete parity-tagged sentinel/member address codec is bijective and preserves bounded word addresses by shift/mask arithmetic',theorem='DynamicLexBFS.PaperIndexedWordTransport.encode_bound'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME word programs refine actual sum-address member-heap source edits with the full expected word bound; arbitrary codec costs are not assumed',theorem='DynamicLexBFS.PaperIndexedWordCost.member_correct_mean')]
    if proof_phase in ['memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperIndexedWordFrame':['keeps_refl','keeps_trans','region_avoids','put_keeps','unlink_keeps','insert_keeps','program_keeps'],
            'PaperMemberWordModel':['vertex_bound','cell_bound','empty_rep','empty_closed','owned_closed','owner_key_value','owner_value_words','read_meaning','owner_write_rep','owner_write_outer','word_domain'],
            'PaperMemberWordLinks':['source_meters','links_correct','next_code','next_bound','next_meaning','owner_write_correct'],
            'PaperMemberWordProgram':['source_guard','source_bounds'],
            'PaperMemberWordCorrect':['noop_correct','charge_correct','read_prefix','edited_correct','branch_correct','program_correct'],
            'PaperMemberWordLoops':['transfer_source','seeding_source','batch_correct','batch_bounds'],
            'PaperMemberWordEmpty':['meaning_correct'],
            'PaperMemberWordCost':['edit_correct_mean','batch_correct_mean','empty_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='memberword',status='accepted_owner_guarded_member_clients_and_linear_batch_expectations',
            model_task='S01.model / S04.expectation: actual owner-dependent member edits, empty test and finite transfer/seeding loops',
            new_member_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            indexed_edits_semantic_disjoint_region_frames_verified=True,
            same_dictionary_member_links_and_owner_refinement_verified=True,
            actual_owner_dependent_branches_and_exact_source_meters_verified=True,
            member_edit_numeric_closure_and_word_domains_derived=True,
            actual_empty_test_semantics_and_complete_word_mean_verified=True,
            actual_transfer_and_seeding_source_equivalence_verified=True,
            finite_member_loops_correct_terminated_and_source_meter_exact=True,
            complete_member_edit_and_linear_batch_retained_seed_means_verified=True,
            outer_heap_fields_preserved_through_member_programs=True,
            full_paper_client_dictionary_trace_instantiated=False,
            full_paper_word_and_address_ranges_verified=False,whole_algorithm_peak_space_verified=False,
            full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='Actual indexed edit programs preserve every structurally disjoint tagged region',theorem='DynamicLexBFS.PaperIndexedWordFrame.program_keeps'),
            dict(claim_id='LEX:thm:complexity',clause='Actual owner write derives the joint owner/link representation in the SAME dictionary and preserves the pointer fields',theorem='DynamicLexBFS.PaperMemberWordModel.owner_write_rep'),
            dict(claim_id='LEX:thm:complexity',clause='Actual encoded member-link edits preserve owners and outer fields while deriving exact source heap/state meters',theorem='DynamicLexBFS.PaperMemberWordLinks.links_correct'),
            dict(claim_id='LEX:complexity:probability',clause='Actual absent/same-owner/active and prepend branches derive the source state, numeric closure and exact word/request meters, with outer frames',theorem='DynamicLexBFS.PaperMemberWordCorrect.program_correct'),
            dict(claim_id='LEX:thm:complexity',clause='The finite transfer source is exactly the existing PaperRecordingCells.transfer',theorem='DynamicLexBFS.PaperMemberWordLoops.transfer_source'),
            dict(claim_id='LEX:thm:complexity',clause='The finite seeding source is exactly the existing PaperRecordingCells.insertMany',theorem='DynamicLexBFS.PaperMemberWordLoops.seeding_source'),
            dict(claim_id='LEX:thm:complexity',clause='Actual finite member loops derive final joint representation, numeric closure and exact source scalar/request work by induction',theorem='DynamicLexBFS.PaperMemberWordLoops.batch_correct'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME finite transfer/seeding word program has complete retained-seed mean at most 4194304*(input length+1) on the explicit numeric word/record domain',theorem='DynamicLexBFS.PaperMemberWordCost.batch_correct_mean'),
            dict(claim_id='LEX:thm:complexity',clause='The actual encoded next-pointer empty test returns precisely the source empty-cell result with unchanged logical contents',theorem='DynamicLexBFS.PaperMemberWordEmpty.meaning_correct'),
            dict(claim_id='LEX:complexity:probability',clause='All four SAME guarded member-edit programs have derived source states, word domains and complete retained-seed mean at most 4194304',theorem='DynamicLexBFS.PaperMemberWordCost.edit_correct_mean'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME actual empty-test word program has source-exact answer and complete retained-seed word mean',theorem='DynamicLexBFS.PaperMemberWordCost.empty_correct_mean')]
    if proof_phase in ['outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperOuterWordModel':['empty_rep','empty_closed','word_domain','outer_of_keeps','members_frame','outer_correct'],
            'PaperOuterWordProgram':['batch_correct','split_correct','append_correct'],
            'PaperOuterWordCost':['split_bounds','append_bounds','split_correct_mean','append_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='outerword',status='accepted_actual_outer_split_append_and_complete_linear_word_means',
            model_task='S01.model / S04.expectation: SAME joint member/outer dictionary, actual split/append and complete linear means',
            new_outer_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            joint_member_outer_empty_model_and_word_domains_derived=True,
            outer_edits_preserve_actual_member_fields_verified=True,
            same_dictionary_actual_split_append_source_states_meters_verified=True,
            actual_returned_empty_test_controls_outer_splice_verified=True,
            complete_split_append_retained_seed_linear_word_means_verified=True,
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['checked_paper_subclauses'] += [
            dict(claim_id='LEX:thm:complexity',clause='Actual outer edits preserve the represented member links and owners in the SAME dictionary',theorem='DynamicLexBFS.PaperOuterWordModel.members_frame'),
            dict(claim_id='LEX:thm:complexity',clause='Actual member batches preserve outer fields and derive the joint state and exact source meters',theorem='DynamicLexBFS.PaperOuterWordProgram.batch_correct'),
            dict(claim_id='LEX:thm:complexity',clause='Actual transfer, returned empty-test branch and outer splice compose to the SAME source split state and exact scalar/request meters',theorem='DynamicLexBFS.PaperOuterWordProgram.split_correct'),
            dict(claim_id='LEX:thm:complexity',clause='Actual seeding and outer insertion compose to the SAME source append-cell state and exact scalar/request meters',theorem='DynamicLexBFS.PaperOuterWordProgram.append_correct'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME composed split has complete retained-seed mean at most 8388608*(input length+1) on the explicit numeric word/record domain',theorem='DynamicLexBFS.PaperOuterWordCost.split_correct_mean'),
            dict(claim_id='LEX:complexity:probability',clause='The SAME composed append-cell has complete retained-seed mean at most 8388608*(input length+1) on the explicit numeric word/record domain',theorem='DynamicLexBFS.PaperOuterWordCost.append_correct_mean')]
    if proof_phase in ['frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperCellWordRange': ['zero_cell', 'empty_cells', 'set_range', 'unlink_range', 'insert_range', 'source_range', 'source_cells', 'split_cells', 'append_cells'], 'PaperFrontWordModel': ['pure_correct', 'charge_correct', 'read_prefix', 'unit_prefix', 'unit_answer', 'member_correct'], 'PaperFrontWordRead': ['front_meaning', 'front_cell', 'peek_meaning', 'peek_bounds', 'peek_codes'], 'PaperFrontWordPop': ['source_guard', 'tail_correct', 'program_correct', 'source_bounds'], 'PaperFrontWordFocus': ['source_guard', 'branch_correct', 'owner_correct', 'program_correct', 'source_bounds'], 'PaperFrontWordCost': ['peek_correct_mean', 'result_mean', 'pop_correct_mean', 'focus_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='frontword',status='accepted_actual_peek_pop_focus_and_complete_constant_word_means',
            model_task='S01.model / S04.expectation: actual front clients and derived cell-pointer numeric range',
            new_front_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['initialized_cell_pointer_range_and_actual_edit_preservation_verified']=True
        receipt['actual_front_read_and_returned_code_bounds_derived']=True
        receipt['same_dictionary_peek_pop_focus_exact_source_answers_states_meters_verified']=True
        receipt['full_front_output_numeric_closure_and_cell_range_preserved']=True
        receipt['complete_front_clients_retained_seed_constant_word_means_verified']=True
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual empty sentinel initialization derives the numeric cell-pointer range without an output-invariant premise', 'theorem': 'DynamicLexBFS.PaperCellWordRange.empty_cells'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Every actual outer edit preserves the numeric cell-pointer range on its bounded cell endpoints', 'theorem': 'DynamicLexBFS.PaperCellWordRange.source_cells'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual split preserves the cell-pointer range on its computed empty-test branch', 'theorem': 'DynamicLexBFS.PaperCellWordRange.split_cells'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual append-cell preserves the cell-pointer range', 'theorem': 'DynamicLexBFS.PaperCellWordRange.append_cells'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual encoded peek derives exact source answer, unchanged logical records and exact scalar/request meters', 'theorem': 'DynamicLexBFS.PaperFrontWordRead.peek_meaning'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Bounds of the cell and vertex returned by actual peek follow from proved numeric pointer closure', 'theorem': 'DynamicLexBFS.PaperFrontWordRead.peek_codes'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME actual pop derives its source answer/state/meters and preserves joint representation, numeric closure and cell-pointer range', 'theorem': 'DynamicLexBFS.PaperFrontWordPop.program_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME owner-dependent named focus derives its source answer/state/meters and preserves joint representation, numeric closure and cell-pointer range', 'theorem': 'DynamicLexBFS.PaperFrontWordFocus.program_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual peek has complete retained-seed constant expected word work on the explicit numeric word/record domain', 'theorem': 'DynamicLexBFS.PaperFrontWordCost.peek_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual pop has complete retained-seed constant expected word work on the explicit numeric word/record domain', 'theorem': 'DynamicLexBFS.PaperFrontWordCost.pop_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual named focus has complete retained-seed constant expected word work on the explicit numeric word/record domain', 'theorem': 'DynamicLexBFS.PaperFrontWordCost.focus_correct_mean'}]
    if proof_phase in ['certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperCertificateWord': ['decode_columns', 'field_bound', 'make_bound', 'child_bound', 'branch_bound', 'empty_closed', 'write_closed', 'empty_rep', 'old_tag_disjoint', 'key_value', 'column_word_bound', 'get_meaning', 'write_meaning', 'rows_lookup', 'write_rep', 'read_meaning', 'rows_frame', 'write_frame', 'write_correct', 'frame_partition', 'fork_correct', 'replace_correct', 'pop_correct', 'source_bounds', 'correct_mean', 'fork_correct_mean', 'replace_correct_mean', 'pop_correct_mean'], 'PaperCellMapWord': ['empty_rep', 'empty_closed', 'key_value', 'read_meaning', 'write_rep', 'write_closed', 'write_other', 'write_node_frame', 'node_frame', 'write_partition_frame', 'hit_correct', 'pop_correct', 'hit_frames', 'pop_frames', 'read_mean', 'write_mean', 'hit_mean', 'pop_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='certificateword',status='accepted_actual_certificate_records_cell_maps_and_constant_word_means',
            model_task='S01.model / S04.expectation: actual fixed-field certificate records and cell-map clients',
            new_certificate_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['fixed_certificate_record_encoding_decode_and_field_word_bounds_verified']=True
        receipt['actual_seven_request_record_read_write_refinement_and_frames_verified']=True
        receipt['actual_fork_replace_certificate_pop_counter_source_meter_refinement_verified']=True
        receipt['certificate_cell_map_actual_read_write_hit_pop_refinement_verified']=True
        receipt['node_cell_map_and_partition_disjoint_frames_verified']=True
        receipt['complete_certificate_and_cell_map_retained_seed_word_means_verified']=True
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'All actual certificate-node variants have an exact seven-word decoding, including root/hit/pop branches', 'theorem': 'DynamicLexBFS.PaperCertificateWord.decode_columns'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual seven-request node overwrite derives the represented heap write, numeric closure, exact scalar/request meters and disjoint field frame', 'theorem': 'DynamicLexBFS.PaperCertificateWord.write_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual seven-request node read returns precisely the existing optional node with unchanged logical contents and exact meters', 'theorem': 'DynamicLexBFS.PaperCertificateWord.read_meaning'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual source-order certificate fork derives the existing source heap/counter, numeric bounds, complete field meters and disjoint frame', 'theorem': 'DynamicLexBFS.PaperCertificateWord.fork_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual certificate replacement derives the existing source heap/counter and complete field meters', 'theorem': 'DynamicLexBFS.PaperCertificateWord.replace_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual certificate-pop branches derive the existing source heap/counter and complete field meters', 'theorem': 'DynamicLexBFS.PaperCertificateWord.pop_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual certificate fork has a complete retained-seed constant word mean on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperCertificateWord.fork_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual certificate replacement has a complete retained-seed constant word mean on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperCertificateWord.replace_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual certificate-pop has a complete retained-seed constant word mean on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperCertificateWord.pop_correct_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Certificate writes preserve actual member/owner/outer fields in the SAME dictionary', 'theorem': 'DynamicLexBFS.PaperCertificateWord.frame_partition'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual cell-map hit has exact source map, preserved numeric closure and complete request meters', 'theorem': 'DynamicLexBFS.PaperCellMapWord.hit_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual cell-map pop has exact source map and meters in both empty/nonempty branches', 'theorem': 'DynamicLexBFS.PaperCellMapWord.pop_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Certificate-node field frames preserve the actual cell-map representation', 'theorem': 'DynamicLexBFS.PaperCellMapWord.node_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual cell-map hit preserves certificate and member/outer representation in the SAME dictionary', 'theorem': 'DynamicLexBFS.PaperCellMapWord.hit_frames'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual cell-map pop preserves certificate and member/outer representation in the SAME dictionary', 'theorem': 'DynamicLexBFS.PaperCellMapWord.pop_frames'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual cell-map read has exact returned handle and a complete retained-seed constant word mean', 'theorem': 'DynamicLexBFS.PaperCellMapWord.read_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual cell-map write has exact updated map and a complete retained-seed constant word mean', 'theorem': 'DynamicLexBFS.PaperCellMapWord.write_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual cell-map hit has a complete retained-seed constant word mean', 'theorem': 'DynamicLexBFS.PaperCellMapWord.hit_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual cell-map pop has a complete retained-seed constant word mean', 'theorem': 'DynamicLexBFS.PaperCellMapWord.pop_mean'}]
    if proof_phase in ['machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperMachineFrame': ['bind_frame', 'charge_frame', 'tagged_avoids', 'links_frame', 'owner_frame', 'edited_frame', 'branch_frame', 'member_frame', 'batch_frame', 'outer_frame', 'split_frame', 'pop_tail_frame', 'pop_frame', 'node_rep', 'map_rep'], 'PaperMachineWord': ['part_model', 'certificate_model', 'target_bound', 'split_correct', 'pop_correct', 'fork_counter', 'split_counters', 'split_bounds', 'pop_bounds'], 'PaperMachineWordLoop': ['cell_mono', 'loop_correct', 'loop_counters', 'loop_correct_mean', 'split_correct_mean', 'pop_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='machineword',status='accepted_composed_machine_pop_split_loop_and_complete_word_means',
            model_task='S01.model / S04.expectation: actual machine pop/split and grouped loop composition',
            new_machine_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['actual_member_split_pop_semantic_tag7_frames_verified']=True
        receipt['actual_map_target_bound_and_same_dictionary_machine_model_derived']=True
        receipt['actual_machine_pop_split_source_states_registers_and_complete_meters_verified']=True
        receipt['actual_grouped_machine_loop_correct_terminated_and_volume_derived']=True
        receipt['actual_machine_counter_and_slot_growth_derived']=True
        receipt['complete_retained_seed_machine_step_and_group_loop_word_means_verified']=True
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual owner-dependent member edits preserve all bounded tag-7 fields using the real semantic reads and pointer bounds', 'theorem': 'DynamicLexBFS.PaperMachineFrame.member_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual partition split preserves certificate and cell-map tagged fields on its executed empty-test branch', 'theorem': 'DynamicLexBFS.PaperMachineFrame.split_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual front pop preserves certificate and cell-map tagged fields with returned code bounds derived from peek', 'theorem': 'DynamicLexBFS.PaperMachineFrame.pop_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The machine target handle is bounded by the actual cell-map lookup/default-0 and old map closure', 'theorem': 'DynamicLexBFS.PaperMachineWord.target_bound'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine split composes map lookup, partition split, certificate fork and map writes to the SAME source state/registers, with joint representation, numeric closure and exact complete word/request normalization', 'theorem': 'DynamicLexBFS.PaperMachineWord.split_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine pop composes map lookup, front pop, computed empty test, certificate pop and map update to the SAME source state/registers with joint representation, numeric closure and exact complete word/request normalization', 'theorem': 'DynamicLexBFS.PaperMachineWord.pop_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine split has derived full scalar/request work linear in the supplied hit list length', 'theorem': 'DynamicLexBFS.PaperMachineWord.split_bounds'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine pop has derived constant full scalar/request work', 'theorem': 'DynamicLexBFS.PaperMachineWord.pop_bounds'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME actual finite split loop derives the source final joint state/registers, termination and full scalar/request volume linear in group count and actual hit mass', 'theorem': 'DynamicLexBFS.PaperMachineWordLoop.loop_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual executed split branches derive certificate-counter growth and exact next-slot growth across the finite source loop', 'theorem': 'DynamicLexBFS.PaperMachineWordLoop.loop_counters'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME composed machine split has complete retained-seed linear expected word work on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperMachineWordLoop.split_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME composed machine pop has complete retained-seed constant expected word work on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperMachineWordLoop.pop_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME composed finite split loop has complete retained-seed expected word work linear in group count plus actual hit mass, with actual source output and derived joint invariants', 'theorem': 'DynamicLexBFS.PaperMachineWordLoop.loop_correct_mean'}]
    if proof_phase in ['groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperGroupingArena': ['chain_head', 'chain_length', 'chain_mono', 'chain_fresh', 'pushed_chain', 'empty_closed', 'pushed_closed', 'walk_correct', 'release_meaning'], 'PaperGroupingWordModel': ['head_key_value', 'edit_frame', 'machine_frame', 'reset_counts', 'reset_lookup', 'reset_frame', 'reset_rep', 'push_rep'], 'PaperGroupingWordProgram': ['push_correct', 'accumulate_correct', 'emit_correct'], 'PaperGroupingWord': ['keys_domain', 'group_correct', 'group_mean'], 'PaperGroupingCollect': ['collect_correct', 'collected_bounds', 'grouped_bounds'], 'PaperRefineWord': ['refine_correct', 'refine_mean', 'pop_counters', 'advance_correct', 'advance_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='groupingword',status='accepted_computed_grouping_refinement_advance_and_complete_word_means',
            model_task='S01.model / S04.expectation: actual grouping, refinement and advancing composition',
            new_grouping_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False)
        receipt['actual_bounded_local_scratch_chains_and_walks_verified']=True
        receipt['actual_touched_head_reset_and_record_release_accounted']=True
        receipt['actual_grouping_derived_from_collected_pairs_and_machine_frames_verified']=True
        receipt['same_source_refinement_and_advance_composed_with_derived_invariants']=True
        receipt['complete_retained_seed_grouping_refinement_advance_means_verified']=True
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Fresh local scratch records derive bounded decreasing chains; actual pointer walks terminate and visit exactly their represented bucket length', 'theorem': 'DynamicLexBFS.PaperGroupingArena.walk_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Executed scratch allocation preserves bounded word values and strictly decreasing next pointers', 'theorem': 'DynamicLexBFS.PaperGroupingArena.pushed_closed'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Scratch head edits preserve the SAME represented partition, certificate and cell map', 'theorem': 'DynamicLexBFS.PaperGroupingWordModel.machine_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The actual touched-input reset establishes empty bucket heads without an assumed scratch-empty contract', 'theorem': 'DynamicLexBFS.PaperGroupingWordModel.reset_rep'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual owner-keyed grouping accumulation derives its logical buckets, local counter, exact full scalar/request counts and field frames', 'theorem': 'DynamicLexBFS.PaperGroupingWordProgram.accumulate_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual head reads and local pointer walks emit stable buckets with exact complete word/request counts and unchanged dictionary records', 'theorem': 'DynamicLexBFS.PaperGroupingWordProgram.emit_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME grouping procedure derives the exact source groups, linear full word/request work, machine-field frames and cleared touched heads; local records are explicitly released', 'theorem': 'DynamicLexBFS.PaperGroupingWord.group_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual grouping procedure has complete retained-seed expected word cost linear in its input pair count', 'theorem': 'DynamicLexBFS.PaperGroupingWord.group_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual owner collection derives the source pair list and exact full scalar/request work', 'theorem': 'DynamicLexBFS.PaperGroupingCollect.collect_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual collected pairs derive bounded source cells and vertices from the old partition invariant', 'theorem': 'DynamicLexBFS.PaperGroupingCollect.collected_bounds'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The computed stable groups inherit source-cell and hit-vertex bounds from the actual collected pairs', 'theorem': 'DynamicLexBFS.PaperGroupingCollect.grouped_bounds'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual collection, stable grouping and the checked machine split loop compose to the SAME source refinement with derived joint invariants, termination and complete work linear in neighbor count', 'theorem': 'DynamicLexBFS.PaperRefineWord.refine_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual computed-group refinement has complete retained-seed expected word work linear in neighbor count', 'theorem': 'DynamicLexBFS.PaperRefineWord.refine_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine pop branches derive certificate-counter and slot growth for the subsequent refinement', 'theorem': 'DynamicLexBFS.PaperRefineWord.pop_counters'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual machine pop followed by computed-group refinement derives the SAME source advance, joint invariants, termination and complete linear scalar/request bounds', 'theorem': 'DynamicLexBFS.PaperRefineWord.advance_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME composed advancing procedure has complete retained-seed expected word work linear in neighbor count', 'theorem': 'DynamicLexBFS.PaperRefineWord.advance_mean'}]
    if proof_phase in ['groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        review=read(HERE/'GROUPING_WORD_SIX_ATTEMPT_REVIEW.json')
        assert review['submissions']==6 and not review['exit_achieved'] and review['next_card']=='groupingjoin'
        assert review['maximum_join_submissions']==3
        assert 1<=args.attempt<=(6 if proof_phase in ['recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else 3)
        decls=['collect_cons','refine_value','advance_value']
        assert set(frozen['theorem_names']['PaperGroupingSource'])=={'DynamicLexBFS.PaperGroupingSource.'+n for n in decls}
        assert all('DynamicLexBFS.PaperGroupingSource.'+n in names for n in decls)
        receipt.update(card='groupingjoin',new_grouping_word_declarations=receipt['new_grouping_word_declarations']+3,
            grouping_six_attempt_review_path='bfs/formal/paper/GROUPING_WORD_SIX_ATTEMPT_REVIEW.json',
            grouping_six_attempt_review_sha256=sha(HERE/'GROUPING_WORD_SIX_ATTEMPT_REVIEW.json'),
            explicit_public_source_equation_composition_verified=True)
        receipt['checked_paper_subclauses'] += [dict(claim_id='LEX:thm:complexity',
            clause='Explicit public source-result equation used by the SAME collection/refinement/advancement composition',
            theorem='DynamicLexBFS.PaperGroupingSource.'+n) for n in decls]
    if proof_phase in ['recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRecordingWordSource': ['focus_base', 'advance_base', 'replay_base', 'extract_base', 'replay_equation', 'create_base'], 'PaperRecordingWordGraph': ['read_meaning', 'head_bound'], 'PaperRecordingWordFrame': ['append_frame', 'focus_branch_frame', 'focus_owner_frame', 'focus_frame', 'focus_bound'], 'PaperRecordingWordStep': ['advance_correct', 'refine_counters', 'advance_counters'], 'PaperRecordingWordReplay': ['replay_correct', 'replay_mean', 'replay_source_result'], 'PaperRecordingWordHeader': ['vacant_model', 'node_model', 'map_model', 'program_correct', 'state_counters', 'header_source', 'rows_source'], 'PaperRecordingWordSeed': ['seed_correct', 'seed_bounds', 'erase_mem', 'rows_bounded', 'create_state', 'create_correct', 'create_counters'], 'PaperRecordingWordSearch': ['source_search', 'search_correct', 'search_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='recordingword',status='accepted_initialized_named_recording_search_projection_and_complete_word_means',
            model_task='S01.model / S04.expectation: actual initialization and named replay/search',
            new_recording_word_declarations=sum(len(frozen['theorem_names'][m]) for m in required),
            full_paper_client_dictionary_trace_instantiated=False,full_paper_word_and_address_ranges_verified=False,
            whole_algorithm_peak_space_verified=False,full_expected_runtime_proved=False,whole_paper_verified=False,
            full_static_recording_extraction_and_verifier_word_mean_verified=False,
            dynamic_visited_representation_verified=False,readonly_graph_input_construction_and_global_storage_verified=False)
        receipt['static_recording_observable_base_projection_equivalence_verified']=True
        receipt['actual_readonly_word_RAM_adjacency_walks_counted']=True
        receipt['actual_root_isolating_word_initialization_and_seeding_verified']=True
        receipt['actual_named_focus_advance_projection_and_growth_verified']=True
        receipt['actual_finite_named_replay_projection_invariants_termination_and_costs_verified']=True
        receipt['actual_initialized_search_complete_retained_seed_word_mean_verified']=True
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Actual named replay has exactly the original source base-state projection; no visited query law or dynamic visited refinement is asserted', 'theorem': 'DynamicLexBFS.PaperRecordingWordSource.replay_base'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Static certificate extraction is independent of visited whenever the source base state is equal', 'theorem': 'DynamicLexBFS.PaperRecordingWordSource.extract_base'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual read-only word-RAM adjacency head and linked-row traversal returns the source row with exact charged linear work', 'theorem': 'DynamicLexBFS.PaperRecordingWordGraph.read_meaning'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual partition row seeding preserves certificate and cell-map fields', 'theorem': 'DynamicLexBFS.PaperRecordingWordFrame.append_frame'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual named focus preserves certificate/cell-map fields and derives returned source-cell bounds', 'theorem': 'DynamicLexBFS.PaperRecordingWordFrame.focus_bound'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual focus, charged adjacency traversal and computed-group advancement derive the source base projection, joint invariants and complete linear volume', 'theorem': 'DynamicLexBFS.PaperRecordingWordStep.advance_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual successful named advancement derives certificate-counter and slot growth from executed grouping/pop branches', 'theorem': 'DynamicLexBFS.PaperRecordingWordStep.advance_counters'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual finite named replay derives source success/rejection, base invariants, termination and full work linear in order length plus actual row mass', 'theorem': 'DynamicLexBFS.PaperRecordingWordReplay.replay_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME finite named replay has a complete retained-seed expected word bound on explicit numeric input margins', 'theorem': 'DynamicLexBFS.PaperRecordingWordReplay.replay_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual root-isolating header construction derives the joint machine model from empty stores with constant complete work', 'theorem': 'DynamicLexBFS.PaperRecordingWordHeader.program_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual finite member/outer row seeding derives source partition state, joint invariants and exact complete scalar/request meters', 'theorem': 'DynamicLexBFS.PaperRecordingWordSeed.seed_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual root erase, header construction and row seeding derive the exact source initializer base, joint invariants and complete linear word/request bounds', 'theorem': 'DynamicLexBFS.PaperRecordingWordSeed.create_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual source initialization derives constant certificate-counter and slot bounds rather than supplying desired registers', 'theorem': 'DynamicLexBFS.PaperRecordingWordSeed.create_counters'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual initialization and named replay compose to the SAME source search projection, deriving its full initialized invariant, termination and linear operation bounds', 'theorem': 'DynamicLexBFS.PaperRecordingWordSearch.search_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME initialized search has complete retained-seed expected word work linear in vertex/order counts plus actual row mass, on the explicit graph and finite-word domain', 'theorem': 'DynamicLexBFS.PaperRecordingWordSearch.search_mean'}]
    if proof_phase in ['extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperExtractionWordDomain': ['stored_cell_slot', 'model_cells', 'stored_model_cells'], 'PaperExtractionWordMembers': ['walk_meaning', 'read_meaning'], 'PaperExtractionWordRead': ['read_meaning', 'extract_meaning', 'extract_complete_units'], 'PaperExtractionWordCorrect': ['extract_correct', 'extract_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='extractionword',status='accepted_actual_certificate_extraction_correct_complete_word_and_mean_bounds',
            model_task='S04.expectation / S02.interfaces: actual certificate extraction',
            new_extraction_word_declarations=sum(len(ds) for ds in required.values()),
            actual_stored_cell_encoding_from_source_shape_derived=True,
            actual_member_and_node_extraction_source_results_and_complete_meters_verified=True,
            actual_valid_extraction_correct_linear_cost_and_retained_seed_mean_verified=True,
            full_static_recording_extraction_and_verifier_word_mean_verified=False)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Encoded certificate cell payload bounds follow from the actual source footprint, stored shape and next-slot invariant', 'theorem': 'DynamicLexBFS.PaperExtractionWordDomain.stored_model_cells'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Executed member-link traversal has exactly the source output and complete scalar/request meters for every fuel and rejection branch', 'theorem': 'DynamicLexBFS.PaperExtractionWordMembers.walk_meaning'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Executed node/member extraction has the exact source output, preserves records and normalizes all complete word/request counts', 'theorem': 'DynamicLexBFS.PaperExtractionWordRead.read_meaning'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual valid stored-certificate extraction derives the correct tree and complete linear word/request bounds from source shape, root and fuel invariants', 'theorem': 'DynamicLexBFS.PaperExtractionWordCorrect.extract_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME valid stored-certificate extraction has complete retained-seed expected word work linear in nodes plus vertices on the explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperExtractionWordCorrect.extract_mean'}]
    if proof_phase in ['recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRecordWordMeasure': ['count_exact', 'measure_meaning', 'measure_source'], 'PaperRecordWordDomain': ['paper_bounds', 'source_model', 'row_bound', 'measurement_domain'], 'PaperRecordWordSearch': ['search_paper'], 'PaperRecordWordProgram': ['record_correct'], 'PaperRecordWordMean': ['record_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='recordjoin',status='accepted_actual_canonical_recorder_complete_correctness_word_bounds_and_means',
            model_task='S04.expectation / S02.interfaces: SAME complete canonical recorder',
            new_record_join_declarations=10,actual_graph_measurement_and_row_counting_full_cost_derived=True,
            actual_recorder_source_invariant_root_and_fuel_from_paper_inputs_derived=True,
            actual_canonical_recording_word_program_composed=True,
            complete_retained_seed_canonical_recording_word_mean_verified=True,
            full_static_recording_extraction_and_verifier_word_mean_verified=False)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Actual immutable adjacency traversal and charged row counting compute graph sizes with exact linear scalar work, no dictionary calls and unchanged stores/cursor', 'theorem': 'DynamicLexBFS.PaperRecordWordMeasure.measure_meaning'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual graph measurement returns exactly the source recorder size values', 'theorem': 'DynamicLexBFS.PaperRecordWordMeasure.measure_source'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Paper graph/order hypotheses derive order length, adjacency mass, certificate node and vertex bounds needed by the actual recorder', 'theorem': 'DynamicLexBFS.PaperRecordWordDomain.paper_bounds'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The actual initialized source search derives its stored-certificate model and root safety from the paper replay-valid order', 'theorem': 'DynamicLexBFS.PaperRecordWordDomain.source_model'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The actual initialized word search instantiates its source model, numeric invariants and complete linear word/request bounds from paper inputs and a structural word-size margin', 'theorem': 'DynamicLexBFS.PaperRecordWordSearch.search_paper'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME composed graph-measurement/search/extraction program returns the exact source canonical tree, with derived invariant/fuel and complete linear operation bounds', 'theorem': 'DynamicLexBFS.PaperRecordWordProgram.record_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME complete canonical recorder has a retained-seed full word mean linear in graph size on its explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperRecordWordMean.record_mean'}]
    if proof_phase in ['recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        receipt['checked_paper_subclauses'].append(dict(claim_id='LEX:thm:complexity',
            clause='All actual measurement-tail vertex/arc/sum/fuel registers and every reached row-count tail fit the word domain, derived from the structural input-size margin',
            theorem='DynamicLexBFS.PaperRecordWordDomain.measurement_domain'))
    if proof_phase in ['verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperVerifierWordTable': ['key_value', 'read_meaning', 'write_meaning', 'write_lookup', 'write_frame', 'write_counts'], 'PaperVerifierWordReset': ['reset_correct', 'both_correct'], 'PaperVerifierWordBuild': ['source_bounds', 'build_correct'], 'PaperVerifierWordConsume': ['consume_correct'], 'PaperVerifierWordBag': ['check_meaning', 'check_correct', 'check_mean'], 'PaperVerifierWordCompare': ['ordered_requests', 'compare_meaning', 'compare_correct', 'compare_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='verifierword',status='accepted_actual_count_reset_multiset_and_tree_comparison_word_means',
            model_task='S04.expectation / S02.interfaces: actual multiset and tree comparison',
            new_verifier_word_declarations=18,
            actual_scratch_key_reset_derived_without_zero_map_premise=True,
            actual_bounded_count_build_consume_source_and_complete_meters_verified=True,
            actual_multiset_and_tree_compare_correct_complete_word_means_verified=True,
            candidate_identity_leaf_rest_null_residue_word_composition_verified=False,
            canonical_record_compare_word_pipeline_composed=False,
            full_static_recording_extraction_and_verifier_word_mean_verified=False)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Actual bounded tagged scratch-table read/write requests have the proved point-lookup and count-representation laws', 'theorem': 'DynamicLexBFS.PaperVerifierWordTable.write_lookup'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual scratch reset traverses exactly its queried keys with exact complete work and requests, allowing duplicate keys and arbitrary old contents', 'theorem': 'DynamicLexBFS.PaperVerifierWordReset.reset_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Two actual key-list resets derive the required zero counts on the entire query domain without a zero-map or fresh-table premise', 'theorem': 'DynamicLexBFS.PaperVerifierWordReset.both_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual source count construction derives bounded counts and mass from list length', 'theorem': 'DynamicLexBFS.PaperVerifierWordBuild.source_bounds'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual reply-driven count construction derives the exact source counts and mass with complete linear meters', 'theorem': 'DynamicLexBFS.PaperVerifierWordBuild.build_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual bounded count reads and decrements return exactly the source consumption result, including rejection branches, with complete linear meters', 'theorem': 'DynamicLexBFS.PaperVerifierWordConsume.consume_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME fully initialized multiset checker decides exact permutation including multiplicities on arbitrary old scratch stores', 'theorem': 'DynamicLexBFS.PaperVerifierWordBag.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME reset/build/consume multiset program has a complete retained-seed linear word mean', 'theorem': 'DynamicLexBFS.PaperVerifierWordBag.check_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The reused ordered-annotation comparison is request-free', 'theorem': 'DynamicLexBFS.PaperVerifierWordCompare.ordered_requests'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME simultaneous tree comparison, including actual multiset checks, returns the exact source result with complete linear scalar/request bounds', 'theorem': 'DynamicLexBFS.PaperVerifierWordCompare.compare_meaning'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME bounded-word tree comparator decides exact history equivalence without assuming candidate correctness', 'theorem': 'DynamicLexBFS.PaperVerifierWordCompare.compare_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME simultaneous tree comparator has a complete retained-seed linear word mean on its explicit numeric domain', 'theorem': 'DynamicLexBFS.PaperVerifierWordCompare.compare_mean'}]
    if proof_phase in ['verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        review=read(HERE/'VERIFIER_WORD_SIX_ATTEMPT_REVIEW.json')
        assert review['submissions']==6 and not review['exit_achieved'] and review['next_card']=='verifierjoin'
        assert review['maximum_join_submissions']==3 and 1<=args.attempt<=(6 if proof_phase in ['verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else 3)
        decls=['removed_mass', 'consume_nil', 'consume_zero', 'consume_positive', 'bag_value', 'compare_cells', 'compare_cell_done', 'compare_cell_branch', 'compare_done_cell', 'compare_done', 'compare_done_branch', 'compare_branch_cell', 'compare_branch_done', 'compare_branches']
        assert set(frozen['theorem_names']['PaperVerifierWordSource'])=={'DynamicLexBFS.PaperVerifierWordSource.'+n for n in decls}
        assert all('DynamicLexBFS.PaperVerifierWordSource.'+n in names for n in decls)
        receipt.update(card='verifierjoin',status='accepted_source_equation_composed_count_multiset_and_tree_word_means',
            new_verifier_word_join_declarations=32,new_public_verifier_source_equations=14,
            explicit_verifier_source_transition_and_result_transport_verified=True,
            verifier_six_attempt_review_path='bfs/formal/paper/VERIFIER_WORD_SIX_ATTEMPT_REVIEW.json',
            verifier_six_attempt_review_sha256=sha(HERE/'VERIFIER_WORD_SIX_ATTEMPT_REVIEW.json'))
        receipt['checked_paper_subclauses'].append(dict(claim_id='LEX:prop:verify',
            clause='Explicit public source-state/result equations compose the SAME bounded count, multiset and tree-comparison clients without an output or cost premise',
            theorem='DynamicLexBFS.PaperVerifierWordSource.consume_positive'))
    if proof_phase in ['verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperVerifierWriteScope': ['charge_writes', 'bind_writes', 'meaning_frame', 'action_region', 'read_writes', 'write_writes', 'other_region'], 'PaperVerifierCountFrames': ['reset_writes', 'both_writes', 'build_writes', 'consume_writes', 'bag_writes', 'bag_frame', 'bag_other_row'], 'PaperVerifierMapSource': ['install_nil', 'install_cons', 'agrees_nil', 'agrees_equal', 'agrees_unequal', 'check_value', 'keys_exact'], 'PaperVerifierMapInit': ['sweep_correct', 'sweep_writes'], 'PaperVerifierMapBasic': ['rep_after_other', 'write_rep', 'install_correct', 'install_writes'], 'PaperVerifierMapAgrees': ['agrees_correct', 'agrees_writes'], 'PaperVerifierMapCheck': ['check_correct', 'check_mean'], 'PaperVerifierIdentitySource': ['scan_nil', 'scan_positive', 'scan_negative', 'identity_value', 'ids_result', 'ids_requests'], 'PaperVerifierIdentityScan': ['scan_correct', 'scan_writes'], 'PaperVerifierIdentityWord': ['list_correct', 'list_characterization', 'check_correct', 'check_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='verifiermaps',status='accepted_actual_namespace_frames_integer_map_and_identity_word_means',
            model_task='S02.interfaces / S04.expectation: actual frames, integer maps and candidate identity',
            new_verifier_maps_declarations=43,
            actual_verifier_program_write_scopes_and_map_namespace_frames_derived=True,
            actual_integer_handle_map_checker_source_complete_cost_and_mean_verified=True,
            actual_candidate_identity_source_complete_cost_and_mean_verified=True,
            nullable_rest_value_encoding_and_validation_instantiated=False,
            expected_candidate_map_population_word_composition_verified=False,
            candidate_identity_leaf_rest_null_residue_word_composition_verified=False,
            canonical_record_compare_word_pipeline_composed=False,
            full_static_recording_extraction_and_verifier_word_mean_verified=False)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'An actual request program proven to write only its syntactic key region preserves every other logical key through execution', 'theorem': 'DynamicLexBFS.PaperVerifierWriteScope.meaning_frame'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual count reset/build/consume/multiset programs have derived write scopes, including all reply branches', 'theorem': 'DynamicLexBFS.PaperVerifierCountFrames.bag_writes'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME multiset checker preserves expected and observed map namespaces with distinct owner/tag codes', 'theorem': 'DynamicLexBFS.PaperVerifierCountFrames.bag_other_row'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual finite initialization erases or sets every queried map key with exact point result, complete linear words and requests', 'theorem': 'DynamicLexBFS.PaperVerifierMapInit.sweep_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual row installation derives the exact source map on its query domain and exact complete word/request meters, preserving missing versus present zero', 'theorem': 'DynamicLexBFS.PaperVerifierMapBasic.install_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual double lookup/value comparison derives the exact source agreement result and linear operation bounds without assuming cache correctness', 'theorem': 'DynamicLexBFS.PaperVerifierMapAgrees.agrees_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME integer-handle map checker executes initialization, supplied row installation, complete multiplicity-aware key-set checking and every value comparison; namespace preservation and source output are derived', 'theorem': 'DynamicLexBFS.PaperVerifierMapCheck.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME complete integer-handle map checker has a retained-seed full word mean linear in rows and domain', 'theorem': 'DynamicLexBFS.PaperVerifierMapCheck.check_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual node identity scanning reads constructed counts and checks nonzero/unique IDs with exact source result and complete linear bounds', 'theorem': 'DynamicLexBFS.PaperVerifierIdentityScan.scan_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual reset/build/scan identity checking decides precisely distinct nonzero supplied IDs on arbitrary old scratch contents', 'theorem': 'DynamicLexBFS.PaperVerifierIdentityWord.list_characterization'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME candidate identity checker includes charged request-free node collection and derives exact source result and complete linear operation bounds', 'theorem': 'DynamicLexBFS.PaperVerifierIdentityWord.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME complete candidate identity checker has a retained-seed linear word mean without a correct-candidate or zero-map premise', 'theorem': 'DynamicLexBFS.PaperVerifierIdentityWord.check_mean'}]
    if proof_phase in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperVerifierNullable': ['code_injective', 'lookup_injective', 'code_bound', 'encode_exact', 'rows_keys', 'rows_length', 'rows_bound', 'put_transport', 'empty_transport', 'install_transport', 'agrees_transport', 'check_transport'], 'PaperVerifierRestWord': ['check_correct', 'check_mean'], 'PaperVerifierPopulateSource': ['cell_nil', 'cell_cons', 'populate_cell', 'populate_done', 'populate_branch'], 'PaperVerifierPopulateModel': ['root_bound', 'leaf_write', 'rest_write'], 'PaperVerifierPopulateCell': ['install_correct'], 'PaperVerifierPopulateWord': ['populate_correct'], 'PaperVerifierPopulateInit': ['initialize_correct', 'build_correct', 'build_mean'], 'PaperVerifierMapFrames': ['writes_mono', 'check_writes', 'check_frame'], 'PaperVerifierCacheSource': ['ids_bound', 'residual_bound', 'prepend_requests', 'residual_requests', 'residual_value', 'validate_value'], 'PaperVerifierCacheWord': ['check_correct', 'check_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='verifiercache',status='accepted_complete_candidate_cache_validation_word_program_and_mean',
            model_task='S02.interfaces / S04.expectation: complete identity/map/null/residue validation',
            new_verifier_cache_declarations=38,
            nullable_rest_value_encoding_and_validation_instantiated=True,
            expected_candidate_map_population_word_composition_verified=True,
            candidate_identity_leaf_rest_null_residue_word_composition_verified=True,
            canonical_record_compare_word_pipeline_composed=False,
            full_static_recording_extraction_and_verifier_word_mean_verified=False)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Missing keys, present null and present targets remain distinct under the actual charged nullable row encoding and source-map transport', 'theorem': 'DynamicLexBFS.PaperVerifierNullable.check_transport'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME charged nullable map checker returns the exact source result, including missing/null/target values and key multiplicities', 'theorem': 'DynamicLexBFS.PaperVerifierRestWord.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME nullable map checker has a complete retained-seed linear word mean', 'theorem': 'DynamicLexBFS.PaperVerifierRestWord.check_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual candidate writes derive both leaf and encoded rest maps from the same constructor traversal, preserving the other map at every write', 'theorem': 'DynamicLexBFS.PaperVerifierPopulateWord.populate_correct'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual queried-key erasure followed by candidate population derives the expected source maps from arbitrary old scratch; no old expected-map premise', 'theorem': 'DynamicLexBFS.PaperVerifierPopulateInit.build_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME initialized candidate map builder has complete linear operations and retained-seed full mean', 'theorem': 'DynamicLexBFS.PaperVerifierPopulateInit.build_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual complete integer-map checking preserves the rest-map namespace by a derived union write footprint', 'theorem': 'DynamicLexBFS.PaperVerifierMapFrames.check_frame'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME complete identity/expected-map/leaf/rest/null/residue program returns the exact source cache-validation result and has a full linear operation bound without assumed cache validity or source maps', 'theorem': 'DynamicLexBFS.PaperVerifierCacheWord.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME complete cache validator has a retained-seed full word mean linear in candidate weight and domain/cache list lengths', 'theorem': 'DynamicLexBFS.PaperVerifierCacheWord.check_mean'}]
    if proof_phase in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperVerifierReplayFields': ['equiv_fits', 'refine_fits', 'pop_fits', 'run_fits', 'initial_fits', 'order_subset', 'canonical_fits'], 'PaperVerifierRecordedDomain': ['population_fits', 'room_from_margin', 'promised_volume'], 'PaperVerifierRecordedSource': ['convert_requests', 'finish_value', 'check_value'], 'PaperVerifierRecordedFinish': ['finish_correct'], 'PaperVerifierRecordedWord': ['check_correct'], 'PaperVerifierRecordedMean': ['fresh_model', 'check_mean', 'check_fresh_mean', 'promised_mean'], 'PaperVerifierRecordedAcceptance': ['fresh_acceptance', 'fresh_recoveries']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='verifierfull',status='accepted_complete_recorded_verifier_full_word_mean_and_recoveries',
            model_task='S02.interfaces / S04.expectation: SAME full recorded verifier',new_verifier_full_declarations=21,
            canonical_output_word_fields_derived_from_replay_equivalence=True,
            standard_input_word_margin_implies_dictionary_record_room=True,
            concrete_fresh_dictionary_instantiated=True,
            full_verifier_RAM_cost_complete=True,
            dictionary_internal_expected_time_field_scope='Legacy flag tracks the full paper clients: the complete static verifier lift is checked here; dynamic higher-history expectation remains open.',
            explicit_partition_materialization_quadratic_witness_verified=False,
            canonical_record_compare_word_pipeline_composed=True,
            full_static_recording_extraction_and_verifier_word_mean_verified=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'Canonical output fields are derived by mathematical replay preservation and recorder history equivalence, without an output-invariant premise or second heap proof', 'theorem': 'DynamicLexBFS.PaperVerifierReplayFields.canonical_fits'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Candidate population bounds follow from the explicit input-word format, permitting invalid candidates', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedDomain.population_fits'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The dictionary record-room margin follows arithmetically from input volume and standard word width; no total-complexity premise', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedDomain.room_from_margin'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The SAME actual complete recorded verifier returns the exact source result and has full linear scalar/request accounting', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedWord.check_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The complete retained-seed word mean is proved for the SAME recorded verifier', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedMean.check_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Concrete one-bucket empty dictionary initialization instantiates the old-model premise', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedMean.fresh_model'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The paper linear candidate-size promise gives a full expected verifier bound proportional to graph volume', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedMean.promised_mean'}, {'claim_id': 'LEX:prop:verify', 'clause': 'For every retained seed the complete verifier accepts exactly the canonical history with valid identity/leaf/rest/null/residue caches', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_acceptance'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Successful SAME verifier execution yields the checked linear order, specified-time fringe and slice-projection recoveries', 'theorem': 'DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_recoveries'}]
    if proof_phase=='partitionoutput':
        required={'PaperPartitionMass': ['cell_mass', 'equiv_mass', 'initial_mass', 'range_remaining_length', 'cells_le_members'], 'PaperPartitionOutput': ['partition_count', 'prefix_valid', 'prefix_mass', 'sum_mass', 'total_mass', 'words_quadratic', 'actual_witness']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        assert closures==[]
        closure=dict(id='LEX:prop:verify',theorem='DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_acceptance',
            supporting_theorems=['DynamicLexBFS.PaperVerifierRecordedWord.check_correct','DynamicLexBFS.PaperVerifierRecordedMean.check_fresh_mean','DynamicLexBFS.PaperVerifierRecordedMean.promised_mean','DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_recoveries','DynamicLexBFS.PaperVerifierRecordedDomain.room_from_margin','DynamicLexBFS.PaperPartitionOutput.prefix_mass','DynamicLexBFS.PaperPartitionOutput.total_mass','DynamicLexBFS.PaperPartitionOutput.actual_witness'],
            source='bfs/formal/paper/PaperVerifierRecordedAcceptance.lean',source_sha256=sha(HERE/'PaperVerifierRecordedAcceptance.lean'),
            conclusion='The SAME actual initialized recorder/conversion/comparison/complete identity-map-null-residue verifier accepts exactly the canonical history with valid caches for every retained seed. Its complete expected word cost is linear in graph volume under the promised linear candidate size; accepted certificates have the checked linear reachable-order, specified-time fringe and slice recoveries. Actual intermediate partitions on the checked rooted star family have n(n+1)/2 member occurrences and quadratic full output-word bounds.',
            model='Supplied replay-valid root-first order covering exactly reachable vertices, finite closed tracked graph and exact adjacency input; standard bounded-word record/dictionary model with explicit input fields, bits>=10, width>=2*bits+4 and 64*input-volume<2^bits. Dictionary room is derived from that input-format margin; concrete one-bucket initialization and one fresh uniform retained affine seed instantiate the proved operation/history mean law. The fixed K linear-size promise includes tree and supplied cache storage. No desired output, invariant, scan multiplicity or total-cost premise. Python/interpreter/ABI/compiler behavior is outside this mathematical claim.',
            type_log=str((out/'PaperTypes.log').relative_to(REPO)).replace('\\','/'),type_log_sha256=sha(out/'PaperTypes.log'),
            kernel_result=str((out/'result.json').relative_to(REPO)).replace('\\','/'),kernel_result_sha256=sha(out/'result.json'),
            exclusions=['Dynamic update expected runtime','Global dynamic-history finite-word/address and simultaneous model-space bounds','Corrected component-update accounting','Ordinary BFS claims','Host-runtime conformance','Whole-paper verification'])
        assert closure['theorem'] in names and all(n in names for n in closure['supporting_theorems'])
        closures.append(closure)
        receipt.update(card='partitionoutput',status='accepted_verifier_proposition_with_actual_partition_output_witness',new_partition_output_declarations=12,
            model_task='S02.interfaces / S08.reconcile: actual partition output and literal verifier-proposition closure',
            explicit_partition_materialization_quadratic_witness_verified=True,closed_mathematical_claims=closures)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:prop:verify', 'clause': 'History-equivalent actual fringes have the same member mass, including the actual time-zero initializer', 'theorem': 'DynamicLexBFS.PaperPartitionMass.equiv_mass'}, {'claim_id': 'LEX:prop:verify', 'clause': 'The actual rooted star replay partition after t pivots has exactly n-t member occurrences', 'theorem': 'DynamicLexBFS.PaperPartitionOutput.prefix_mass'}, {'claim_id': 'LEX:prop:verify', 'clause': 'All n actual intermediate partitions contain exactly n(n+1)/2 member occurrences in total', 'theorem': 'DynamicLexBFS.PaperPartitionOutput.total_mass'}, {'claim_id': 'LEX:prop:verify', 'clause': 'Actual member/cell/partition-header output has quadratic lower and upper bounds on a checked rooted replay family', 'theorem': 'DynamicLexBFS.PaperPartitionOutput.actual_witness'}]
    if proof_phase in ['cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperCacheWordSource': ['up_zero', 'up_step', 'down_zero', 'down_step', 'up_words', 'down_words'], 'PaperCacheWordWalk': ['up_meaning', 'down_meaning'], 'PaperCacheWordMean': ['up_mean', 'down_mean'], 'PaperCacheWordSuffix': ['update_walks']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        assert all(n in names for n in ['DynamicLexBFS.PaperPartitionMass.equiv_mass', 'DynamicLexBFS.PaperPartitionOutput.prefix_mass', 'DynamicLexBFS.PaperPartitionOutput.total_mass', 'DynamicLexBFS.PaperPartitionOutput.actual_witness'])
        receipt.update(card='cachewalk',status='accepted_actual_cached_walk_word_programs_means_and_source_suffix_instantiation',new_cache_walk_declarations=11,
            model_task='S03.maintenance / S04.expectation: actual parent/right cached-handle walk clients',
            actual_cached_parent_and_right_walk_word_programs_verified=True,
            actual_cached_walk_complete_retained_seed_means_verified=True,
            actual_cached_update_source_read_bound_instantiated_in_word_walk_counts=True,
            new_heap_word_model_instantiated_by_active_program=False,
            dynamic_cache_normalization_word_verified=False,dynamic_active_word_update_composed=False,
            explicit_partition_materialization_quadratic_witness_verified=True)
        receipt['checked_paper_subclauses'] += [
            {'claim_id': 'LEX:prop:verify',
             'clause': 'History-equivalent actual fringes have the same member mass, including the actual time-zero initializer',
             'theorem': 'DynamicLexBFS.PaperPartitionMass.equiv_mass'},
            {'claim_id': 'LEX:prop:verify',
             'clause': 'The actual rooted star replay partition after t pivots has exactly n-t member occurrences',
             'theorem': 'DynamicLexBFS.PaperPartitionOutput.prefix_mass'},
            {'claim_id': 'LEX:prop:verify',
             'clause': 'All n actual intermediate partitions contain exactly n(n+1)/2 member occurrences in total',
             'theorem': 'DynamicLexBFS.PaperPartitionOutput.total_mass'},
            {'claim_id': 'LEX:prop:verify',
             'clause': 'Actual member/cell/partition-header output has quadratic lower and upper bounds on a checked rooted replay family',
             'theorem': 'DynamicLexBFS.PaperPartitionOutput.actual_witness'}]
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual reply-driven parent ascent returns the exact source answer, preserves logical records, derives bounded handles and exact complete word/request meters', 'theorem': 'DynamicLexBFS.PaperCacheWordWalk.up_meaning'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual reply-driven right descent returns the exact source answer, preserves logical records, derives bounded handles and exact complete word/request meters', 'theorem': 'DynamicLexBFS.PaperCacheWordWalk.down_meaning'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual parent walk has a full retained-seed expected word bound linear in its derived source read count', 'theorem': 'DynamicLexBFS.PaperCacheWordMean.up_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual right walk has a full retained-seed expected word bound linear in its derived source read count', 'theorem': 'DynamicLexBFS.PaperCacheWordMean.down_mean'}, {'claim_id': 'LEX:extra:cache', 'clause': 'Word walk multiplicities instantiate the actual cached update certificates and derived 2s+4 source-read bound; both walk-entry encodings are explicit, middle word construction remains open', 'theorem': 'DynamicLexBFS.PaperCacheWordSuffix.update_walks'}]
    if proof_phase in ['cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperCacheNormSource': ['heap_overwrite', 'allocated_positive', 'zero_state', 'normalize_tip', 'normalize_frames'], 'PaperCacheNormInstall': ['correct'], 'PaperCacheNormWord': ['correct'], 'PaperCacheNormMean': ['mean', 'cache_and_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='cachenorm',status='accepted_actual_cached_normalization_word_program_source_frames_and_complete_mean',
            new_cache_normalization_declarations=9,
            model_task='S03.maintenance / S04.expectation: actual cached-leaf normalization word program',
            dynamic_cache_normalization_word_verified=True,
            dynamic_normalization_graph_cache_correctness_instantiated=True,
            dynamic_normalization_complete_retained_seed_mean_verified=True,
            dynamic_normalization_unrelated_key_and_source_store_frames_verified=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'The actual reply-driven normalization has exact original source state/answer, derived word-domain preservation, a complete constant word/request meter and unrelated-key frame', 'theorem': 'DynamicLexBFS.PaperCacheNormWord.correct'}, {'claim_id': 'LEX:extra:cache', 'clause': 'Actual normalization preserves partition, visited and completed-vertex stores and the node counter; the fused replacement equals the original collapse', 'theorem': 'DynamicLexBFS.PaperCacheNormSource.normalize_frames'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME normalization word program has a full retained-seed constant expected cost, including actual dictionary execution', 'theorem': 'DynamicLexBFS.PaperCacheNormMean.mean'}, {'claim_id': 'LEX:extra:cache', 'clause': 'The source certificate supplies allocation well-formedness; history/cache correctness composes with the actual normalization word program and full mean', 'theorem': 'DynamicLexBFS.PaperCacheNormMean.cache_and_mean'}]
    if proof_phase in ['rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRowPointerDomain': ['default_bound', 'vars_set', 'address_bound', 'value_bound', 'action_safe', 'code_safe', 'execute_safe'], 'PaperRowWordModel': ['install_closed', 'append_native_safe', 'erase_native_safe', 'head_rep', 'count_rep', 'count_le_next', 'get_index', 'get_head', 'get_count', 'put_lookup', 'metadata_correct'], 'PaperRowWordProgram': ['source_equation', 'source_model', 'source_counter', 'correct', 'transfer_correct'], 'PaperRowWordMean': ['edit_mean', 'transfer_mean', 'graph_edit_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='rowwords',status='accepted_actual_indexed_row_edits_transfers_native_domains_and_graph_word_means',new_indexed_row_declarations=26,
            model_task='S03.maintenance / S04.expectation: actual graph and child-row edits and transfers',
            dynamic_indexed_row_append_erase_word_verified=True,
            dynamic_both_row_transfer_orders_word_verified=True,
            native_pointer_word_domains_and_address_safety_verified=True,
            actual_graph_row_edits_correctness_and_full_expected_cost_instantiated=True,
            indexed_row_expected_cost_is_about_same_actual_program=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Every executed native pointer expression and touched address is word-bounded, and native writes preserve those domains', 'theorem': 'DynamicLexBFS.PaperRowPointerDomain.code_safe'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'The old linked-row model derives cached count at most the allocation frontier; no increment-room or scan bound is assumed', 'theorem': 'DynamicLexBFS.PaperRowWordModel.count_le_next'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Actual reply-driven append and erase execute the checked native pointer code and real dictionary updates with exact source state, derived post-domain and complete word/request meters', 'theorem': 'DynamicLexBFS.PaperRowWordProgram.correct'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Both actual two-row transfer orders compose the same indexed edits, derive the intermediate model and word margin, and have complete bounded meters', 'theorem': 'DynamicLexBFS.PaperRowWordProgram.transfer_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual append/erase client has full retained-seed expected cost including native pointer instructions and actual dictionary execution', 'theorem': 'DynamicLexBFS.PaperRowWordMean.edit_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME actual two-row transfer has full retained-seed expected cost with intermediate dictionary state carried through the composed program', 'theorem': 'DynamicLexBFS.PaperRowWordMean.transfer_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual outgoing/incoming row edits instantiate graph-edit correctness and complete joint expected cost; separate row dictionaries may share the same retained seed', 'theorem': 'DynamicLexBFS.PaperRowWordMean.graph_edit_mean'}]
    if proof_phase in ['rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperRowReadNative': ['read_domain', 'payloads_spec', 'payloads_source', 'handles_source', 'row_source', 'row_correct', 'row_domains', 'fuel_word'], 'PaperRowReadWord': ['correct', 'mean'], 'PaperRowQueryWord': ['native_bound', 'correct', 'mean'], 'PaperRowReadJoin': ['correct', 'mean', 'edited_neighbors_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='rowread',status='accepted_actual_stored_row_queries_traversal_and_updated_neighbor_word_means',new_stored_row_read_declarations=16,
            model_task='S03.maintenance / S04.expectation: actual stored row traversal, queries and post-edit neighbor composition',
            native_stored_row_traversal_word_verified=True,
            indexed_row_queries_word_verified=True,
            edit_then_neighbor_read_same_state_word_mean_verified=True,
            native_row_read_addresses_values_and_counter_domains_verified=True,
            updated_neighbor_relation_and_nodup_instantiated=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual native stored traversal returns the source row with a derived linear degree bound; no row/visit-count contract is supplied', 'theorem': 'DynamicLexBFS.PaperRowReadNative.row_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'All native next/payload load addresses and output vertices are word-bounded from the old model', 'theorem': 'DynamicLexBFS.PaperRowReadNative.row_domains'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The actual cached-count traversal fuel fits the full machine word, derived from old field bounds', 'theorem': 'DynamicLexBFS.PaperRowReadNative.fuel_word'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'The SAME reply-driven row reader uses two real dictionary requests, preserves records and has a complete degree-linear word meter', 'theorem': 'DynamicLexBFS.PaperRowReadWord.correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual stored-row read has a full retained-seed expected bound linear in its returned degree', 'theorem': 'DynamicLexBFS.PaperRowReadWord.mean'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Actual membership, size, first and last queries return the exact source answers with bounded values and constant complete meters', 'theorem': 'DynamicLexBFS.PaperRowQueryWord.correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME four indexed-row query clients have complete constant retained-seed expected costs', 'theorem': 'DynamicLexBFS.PaperRowQueryWord.mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual edit-then-read composes the updated native/dictionary state and derives representation, value domains and complete meters in the updated row degree', 'theorem': 'DynamicLexBFS.PaperRowReadJoin.correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME edit-then-neighbor-read execution has a complete retained-seed expected bound in the updated degree', 'theorem': 'DynamicLexBFS.PaperRowReadJoin.mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual edited-neighbor replies instantiate the updated edge relation and duplicate-freeness; the degree bound belongs to this same execution', 'theorem': 'DynamicLexBFS.PaperRowReadJoin.edited_neighbors_mean'}]
    if proof_phase in ['treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperDynamicScalar': ['code_bound', 'code_injective', 'read_correct', 'put_closed', 'write_correct', 'write_frame', 'put_field', 'read_mean', 'write_mean'], 'PaperScalarMaintenance': ['metadata_correct', 'node_correct', 'node_project', 'node_mean', 'marks_correct', 'marked_frame', 'marks_mean'], 'PaperPrefixScanWord': ['read_correct', 'choose_correct', 'scan_correct', 'query_word_domains', 'scan_mean'], 'PaperNeighborScanWord': ['correct', 'mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='treeclients',status='accepted_actual_dynamic_scalar_flags_and_stored_neighbor_prefix_scan_means',new_dynamic_scalar_scan_declarations=23,
            model_task='S03.maintenance / S04.expectation: actual scalar/tree metadata, flags and stored-neighbor predecessor clients',
            dynamic_scalar_fields_word_verified=True,node_metadata_scalar_projection_instantiated=True,
            actual_flag_loop_word_means_verified=True,actual_prefix_scan_word_mean_verified=True,
            stored_neighbor_and_prefix_scan_same_state_composed=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual scalar writes derive full field representation and word closure with exact constant meters', 'theorem': 'DynamicLexBFS.PaperDynamicScalar.write_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Scalar edits preserve every unrelated dictionary key', 'theorem': 'DynamicLexBFS.PaperDynamicScalar.write_frame'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual scalar reads have full retained-seed constant means', 'theorem': 'DynamicLexBFS.PaperDynamicScalar.read_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual scalar writes have full retained-seed constant means and derived post representation', 'theorem': 'DynamicLexBFS.PaperDynamicScalar.write_mean'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Actual node scalar metadata derives exact source updates and word closure with constant complete meters', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.node_correct'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'The node metadata result equals the scalar projection of the original tree add/remove procedures; child-list composition remains open', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.node_project'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME node metadata client has a full constant retained-seed mean', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.node_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual flag marking/reset loops derive source state and full linear word/request counts from the input list', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.marks_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Flag loops preserve all other scalar fields', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.marked_frame'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME flag marking/reset loops have full retained-seed means linear in actual input length', 'theorem': 'DynamicLexBFS.PaperScalarMaintenance.marks_mean'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Actual reply-driven predecessor scan returns the original source result and derives bounded candidates, read-only records and linear complete meters', 'theorem': 'DynamicLexBFS.PaperPrefixScanWord.scan_correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Position comparison operands and encoded query keys satisfy the explicit local word domains', 'theorem': 'DynamicLexBFS.PaperPrefixScanWord.query_word_domains'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME predecessor scan has a full retained-seed linear mean under explicit local word domains', 'theorem': 'DynamicLexBFS.PaperPrefixScanWord.scan_mean'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Stored neighbor reading and predecessor scanning compose on the SAME records with exact source answer and degree-linear complete meters', 'theorem': 'DynamicLexBFS.PaperNeighborScanWord.correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME composed stored-neighbor/predecessor execution has a full retained-seed mean in actual returned degree', 'theorem': 'DynamicLexBFS.PaperNeighborScanWord.mean'}]
    if proof_phase in ['treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperTreeWordState': ['client_growth'], 'PaperTreeWordSource': ['absent_init', 'node_fields', 'node_valid', 'edge_shape', 'edge_project', 'edge_valid'], 'PaperTreeNodeWord': ['correct_mean'], 'PaperTreeEdgeWord': ['correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='treestate',status='accepted_full_tree_node_edge_state_joins_and_retained_seed_means',new_full_tree_state_declarations=9,
            model_task='S03.maintenance / S04.expectation: full node and edge actual-state joins',
            absent_child_owner_identity_derived=True,full_tree_node_state_join_verified=True,
            full_tree_edge_state_join_verified=True,full_tree_source_models_preserved=True,
            full_tree_node_edge_retained_seed_means_verified=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Actual reply-driven client record growth is bounded by its derived request count', 'theorem': 'DynamicLexBFS.PaperTreeWordState.client_growth'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Absent-node child-row initialization is the identity, derived from old tree ownership and presence', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.absent_init'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'The fused full node procedure has the exact source child/root and scalar fields', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.node_fields'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Original full node addition/removal preserves the related complete tree model under its genuine source preconditions', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.node_valid'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full node creation/removal joins native child/root records and scalar metadata; derives all post representations, models, common cursors, word closure and full retained-seed constant means', 'theorem': 'DynamicLexBFS.PaperTreeNodeWord.correct_mean'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Both real-root and non-root edge branches have exact original full tree state shape', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.edge_shape'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Full edge state scalar fields equal the actual parent write or root-list-only frame', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.edge_project'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original edge attach/detach preserves the related complete tree model from genuine old source preconditions', 'theorem': 'DynamicLexBFS.PaperTreeWordSource.edge_valid'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full edge attach/detach joins root edits or child transfers and actual parent writes; derives all post representations, models, common cursors, word closure and full retained-seed constant means', 'theorem': 'DynamicLexBFS.PaperTreeEdgeWord.correct_mean'}]
    if proof_phase in ['treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperTreeCallGrowth': ['room_mono', 'room_after', 'run_growth', 'unchanged_size', 'node_growth', 'edge_growth'], 'PaperTreeReadWord': ['inspect_correct_mean', 'decode_source', 'parent_correct_mean', 'level_project', 'level_meaning', 'level_correct_mean'], 'PaperTreePrepareSource': ['shape', 'valid', 'root_level_room', 'moved_counter', 'node_frontier', 'edge_frontier', 'frontier'], 'PaperTreePrepareWord': ['correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='treeprepare',status='accepted_tree_queries_level_and_full_preparation_state_cost_joins',new_tree_prepare_declarations=20,
            model_task='S03.maintenance / S04.expectation: actual tree queries, level and full preparation',
            actual_tree_queries_and_level_means_verified=True,full_prepare_state_and_cost_join_verified=True,
            source_prepared_tree_invariant_derived=True,actual_tree_record_growth_instantiated=True,
            prepare_frontier_and_root_increment_domains_derived=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Dictionary run record growth follows from actual request count and correctness; concrete full node/edge calls instantiate it', 'theorem': 'DynamicLexBFS.PaperTreeCallGrowth.run_growth'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Full node execution derives bounded record growth from actual child and scalar clients', 'theorem': 'DynamicLexBFS.PaperTreeCallGrowth.node_growth'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Both full edge branches derive bounded record growth from actual root or transfer/parent clients', 'theorem': 'DynamicLexBFS.PaperTreeCallGrowth.edge_growth'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual raw-parent/root-edge inspection returns source guard values and common post models/cursors with a complete retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreeReadWord.inspect_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual decoded parent query returns the original source answer on the SAME dictionaries with its full retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreeReadWord.parent_correct_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual coupled level read/write derives source scalar state, word closure and complete word/request meter', 'theorem': 'DynamicLexBFS.PaperTreeReadWord.level_meaning'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'The SAME coupled level client preserves the full tree model and derives post representation/native state/cursors, growth and full mean', 'theorem': 'DynamicLexBFS.PaperTreeReadWord.level_correct_mean'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'The original prepare branch shape equals the full node/edge/no-change dispatch', 'theorem': 'DynamicLexBFS.PaperTreePrepareSource.shape'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Original prepare derives the related complete prepared-tree invariant from the old model', 'theorem': 'DynamicLexBFS.PaperTreePrepareSource.valid'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Root level increment room follows from the real old tree model, rather than an extra caller contract', 'theorem': 'DynamicLexBFS.PaperTreePrepareSource.root_level_room'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual source preparation frontier growth is derived from its node and edge branches', 'theorem': 'DynamicLexBFS.PaperTreePrepareSource.frontier'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME preparation uses real guard replies and full node/edge execution; derives all post models/cursors/representation/native state, word closure, prepared-tree invariant, actual record growth and full retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreePrepareWord.correct_mean'}]
    if proof_phase in ['treecontrol','firsthitrow','firsthitjoin']:
        required={'PaperTreeControllerSource': ['growth_add', 'reparent_shape', 'reparent_valid', 'assign_shape', 'assign_valid', 'cleanup_shape', 'cleanup_valid', 'prepared_leaf', 'edge_levels', 'reparent_frontier', 'assign_frontier', 'cleanup_frontier'], 'PaperTreeReparentWord': ['correct_mean'], 'PaperTreeControllerWord': ['assign_correct_mean', 'cleanup_correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='treecontrol',status='accepted_full_tree_reparent_assign_cleanup_state_and_cost_composition',new_tree_controller_declarations=15,
            model_task='S03.maintenance / S04.expectation: full reparent, assign and cleanup composition',
            full_reparent_assign_cleanup_state_cost_joins_verified=True,original_first_hit_and_cleanup_fields_verified=True,
            intermediate_preconditions_and_leaf_safety_derived=True,controller_actual_growth_and_frontier_bounds_verified=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Concrete sequential record growth composes with explicit budgets', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.growth_add'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Original reparent is exactly preparation, attachment and coupled level update', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.reparent_shape'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original full reparent preserves the source model and has the exact first-hit parent/level field update', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.reparent_valid'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Original assign retains its raw-parent guard and level-only branch', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.assign_shape'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original assign has the exact first-hit field operation under the original non-root-parent condition', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.assign_valid'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Original cleanup is exactly preparation followed by node removal', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.cleanup_shape'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original leaf-safe cleanup preserves validity and exactly clears fields, parents and presence', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.cleanup_valid'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Intermediate prepared leaf safety follows from the OLD leaf invariant without scanning or a next-state assumption', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.prepared_leaf'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Both real-edge attachment branches preserve every level', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.edge_levels'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual full source reparent frontier growth is derived', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.reparent_frontier'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual full source assign frontier growth is derived in both branches', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.assign_frontier'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual full source cleanup frontier growth is derived', 'theorem': 'DynamicLexBFS.PaperTreeControllerSource.cleanup_frontier'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full reparent threads actual post tables/native RAM; derives source state/model/fields, all representations/cursors, word domains, record growth and full retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreeReparentWord.correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full assign branches on actual guard replies and derives exact original source state/first-hit fields, all post state/domains/growth and full retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreeControllerWord.assign_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full cleanup derives intermediate leaf safety, exact original source state/erased fields, all post state/domains/growth and full retained-seed mean', 'theorem': 'DynamicLexBFS.PaperTreeControllerWord.cleanup_correct_mean'}]
    if proof_phase in ['firsthitrow','firsthitjoin']:
        required={'PaperFirstHitWordState': ['position_words', 'queries_correct_mean'], 'PaperFirstHitFlagsWord': ['guard_meaning', 'guard_correct_mean', 'flag_true', 'flag_project', 'mark_correct_mean'], 'PaperFirstHitSettledWord': ['inspect_correct_mean', 'settled_correct_mean'], 'PaperFirstHitRowSource': ['root_seen', 'shape', 'correct', 'frontier', 'row_cons', 'row_correct'], 'PaperFirstHitStepWord': ['correct_mean'], 'PaperFirstHitRowWord': ['correct_mean']}
        for module,decls in required.items():
            assert set(frozen['theorem_names'][module])=={'DynamicLexBFS.'+module+'.'+name for name in decls}
            assert all('DynamicLexBFS.'+module+'.'+name in names for name in decls)
        receipt.update(card='firsthitrow',status='accepted_lazy_first_hit_full_step_row_state_and_retained_seed_means',new_first_hit_row_declarations=17,
            model_task='S03.maintenance / S04.expectation: lazy first-hit complete step and adjacency row',
            actual_lazy_guard_and_settled_means_verified=True,full_first_hit_step_and_row_state_cost_joins_verified=True,
            source_pivot_invariants_and_intermediate_domains_derived=True,first_hit_actual_growth_and_degree_mean_verified=True)
        receipt['checked_paper_subclauses'] += [{'claim_id': 'LEX:thm:complexity', 'clause': 'Position comparison operands are word-bounded by the actual old dictionary model and position representation', 'theorem': 'DynamicLexBFS.PaperFirstHitWordState.position_words'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Generic SAME two-table reads preserve full state and derive the mean from computed request/word counts', 'theorem': 'DynamicLexBFS.PaperFirstHitWordState.queries_correct_mean'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual visited/hit reads have exact source flags and computed word/request meter', 'theorem': 'DynamicLexBFS.PaperFirstHitFlagsWord.guard_meaning'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Lazy prefix/mark guard uses actual replies, charges every eager read and derives full post state and mean', 'theorem': 'DynamicLexBFS.PaperFirstHitFlagsWord.guard_correct_mean'}, {'claim_id': 'LEX:lem:correction', 'clause': 'True sparse flag writing equals the original indexed mark', 'theorem': 'DynamicLexBFS.PaperFirstHitFlagsWord.flag_true'}, {'claim_id': 'LEX:extra:child_index', 'clause': 'Actual visited/hit writes have exactly the full source scalar projection', 'theorem': 'DynamicLexBFS.PaperFirstHitFlagsWord.flag_project'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Actual visited/hit flag write derives complete post representation/models/native state, word closure, growth and full mean', 'theorem': 'DynamicLexBFS.PaperFirstHitFlagsWord.mark_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Parent/root inspection is lifted into the SAME tree-plus-position state with all frames and full mean', 'theorem': 'DynamicLexBFS.PaperFirstHitSettledWord.inspect_correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'Settled-parent query uses the actual returned parent key and derives exact source answer, operands, full state and mean', 'theorem': 'DynamicLexBFS.PaperFirstHitSettledWord.settled_correct_mean'}, {'claim_id': 'LEX:lem:correction', 'clause': 'The fixed root cut derives root visitation without copying the prefix', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.root_seen'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original first-hit step has exactly skipped, retained and assigned branches', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.shape'}, {'claim_id': 'LEX:lem:aux', 'clause': 'Original full first-hit step derives source validity/field projection, pivot presence and unchanged pivot level', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.correct'}, {'claim_id': 'LEX:thm:complexity', 'clause': 'Actual source first-hit step has derived child/root frontier growth in every branch', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.frontier'}, {'claim_id': 'LEX:lem:correction', 'clause': 'Original row composes exactly the executed source step and remaining neighbors', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.row_cons'}, {'claim_id': 'LEX:lem:aux', 'clause': 'Original full row derives source validity, exact first-hit fields and pivot presence', 'theorem': 'DynamicLexBFS.PaperFirstHitRowSource.row_correct'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME full first-hit step composes actual queries, full assignment and hit writing with complete source/native/post-state/word/growth/mean conclusions', 'theorem': 'DynamicLexBFS.PaperFirstHitStepWord.correct_mean'}, {'claim_id': 'LEX:complexity:probability', 'clause': 'SAME complete first-hit row derives intermediate invariants/domains, original output and field projection, full post state, growth and degree-linear retained-seed mean', 'theorem': 'DynamicLexBFS.PaperFirstHitRowWord.correct_mean'}]
    if proof_phase=='firsthitjoin':
        review=read(HERE/'FIRST_HIT_ROW_SIX_ATTEMPT_REVIEW.json')
        assert review['submissions']==6 and not review['exit_achieved'] and review['next_card']=='firsthitjoin'
        assert not review['original_statement_changes_permitted'] and not review['algorithm_changes_permitted']
        assert sha(REPO/review['last_frozen_manifest_path'])==review['last_frozen_manifest_sha256']
        assert sha(REPO/review['terminal_failure_path'])==review['terminal_failure_sha256']
        import importlib.util
        spec=importlib.util.spec_from_file_location('first_hit_hygiene',HERE/'round_hygiene.py')
        hygiene=importlib.util.module_from_spec(spec);spec.loader.exec_module(hygiene)
        original_profile=read(HERE/'FIRST_HIT_ROW_HYGIENE.json')
        originals=hygiene.snapshot('firsthitrow',1)
        for module in original_profile['new_modules']:
            hygiene.compare_declarations(original_profile,module,hygiene.declarations(originals[module]),hygiene.declarations((HERE/(module+'.lean')).read_bytes()))
        assert frozen['theorem_names']['PaperFirstHitPositionJoin']==['DynamicLexBFS.PaperFirstHitPositionJoin.correct_mean']
        receipt.update(card='firsthitjoin',status='accepted_typed_position_query_join_and_full_lazy_first_hit_row',new_first_hit_join_declarations=18,
            typed_position_query_reply_state_mean_join_verified=True,original_failed_card_targets_preserved=True,
            first_hit_six_attempt_review_sha256=sha(HERE/'FIRST_HIT_ROW_SIX_ATTEMPT_REVIEW.json'))
        receipt['checked_paper_subclauses'] += [dict(claim_id='LEX:complexity:probability',
            clause='Typed SAME position-query interface derives projected reply, unchanged complete tree cursor/model state, word operands and concrete full mean without generic projection contracts',
            theorem='DynamicLexBFS.PaperFirstHitPositionJoin.correct_mean')]
    if args.record:
        write(HERE/'current_evidence.json',receipt)
        if closures:
            registry_path=HERE/'claim_closures.json'
            registry=read(registry_path) if registry_path.exists() else dict(schema_version=1,claims=[])
            merged={c['id']:c for c in registry['claims']}
            merged.update({c['id']:c for c in closures})
            registry['claims']=[merged[k] for k in sorted(merged)]
            write(registry_path,registry)
    progress=dict(updated_date='2026-11-13',status='in_progress_initialized_growing_histories_checked_full_cost_space_interfaces_open' if args.card=='growing' else 'in_progress_active_cache_repair_checked_growing_histories_open' if args.card=='cacherepair' else 'in_progress_actual_update_prefix_frame_checked_active_cache_walks_open' if args.card=='prefixframe' else 'in_progress_cache_initialized_and_registration_blocks_checked_active_repair_open' if args.card=='cacheinit' else 'in_progress_stored_registration_step_checked_old_cache_instantiation_open' if args.card=='storedregistration' else 'in_progress_canonical_registration_history_and_member_splice_checked' if args.card=='registration' else 'in_progress_registered_all_cases_and_fixed_universe_sequences_checked' if args.card=='frontend' else 'in_progress_checked_core_pointer_rank_and_position_costs' if args.card=='positions' else 'in_progress_checked_registered_core_pointer_and_rank_words' if args.card=='ranks' else 'in_progress_checked_registered_core_and_pointer_words' if args.card=='pointers' else 'in_progress_checked_registered_core',
        obligation_ids=['S01.model','S02.correct','S03.cost']+(['S03.maintenance'] if args.card in ['pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'] else [])+(['S02.termination'] if args.card in ['frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry'] else []),
        claim_ids=frozen['claim_ids'],evidence_path='bfs/formal/paper/current_evidence.json',
        evidence_sha256=sha(HERE/'current_evidence.json') if args.record else None,
        component_scope='Same registered non-inert stored update: joint invariant, root-first replay-valid order covering exactly the new reachable set, certificate size, exact deletion stream and selected suffix charge.',
        missing=['All-entry interface: registration and inert cases.',
                 'Explicit full primitive/model cost interpretation and finite-word/address convention.',
                 'Complete expected-time lift and covered simultaneous model workspace.',
                 'Corrected ordinary BFS obligations S05-S07.'],
        closed_claim_ids=[c['id'] for c in closures],closes_full_paper_claim=bool(closures),whole_paper_verified=False)
    if args.card in ['pointers','ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' Closed first-order clear/append/erase preserve the original stores and field counters, with complete pointer-model word budgets 25/75/109 including setup and branch work, representation preservation and footprint/frame laws.'
        progress['missing'][1]='Remaining graph primitives/full composition and the global finite-word/address convention; the closed pointer fragment is checked.'
    if args.card in ['ranks','positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' Bounded rank-array suffix loops preserve the original stores and selected charge with complete scalar/control word costs; the actual graph update instantiates the range conditions and has rank-replacement words at most 28*s+24.'
        progress['missing'][1]='Remaining graph primitive families/full composition and the global word/address convention; closed pointer and bounded rank fragments are checked.'
    if args.card in ['positions','frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' The actual deferred position write-then-clear preserves intermediate/final bounded ranks and exact stores/selected charges; scalar words are at most 28*s+24 and separate dictionary assignments/erasures total at most 2*s.'
        progress['missing'][1]='Remaining graph primitive families/full composition and the global word/address convention; pointer, rank-array and deferred-position fragments are checked. Dictionary internal time remains separate.'
    if args.card in ['frontend','registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' The registered frontend covers unchanged arcs, unreachable tails, self-loops and backward/active arcs, deriving exact inert replay history and the entire new-graph model; its active branch is the same stored core. Initialization followed by every valid finite fixed-universe edit stream has an actual dispatcher execution and a derived final joint invariant. The guard has at most 64 scalar/control words plus one arc-status and at most two position queries.'
        progress['missing'][0]='New endpoint registration and growing-universe mixed edit sequences; registered all-case correctness and fixed-universe initialized executions are checked.'
        progress['missing'].append('Remaining verifier/projection/component/output interface obligations S02.interfaces and exact statement reconciliation.')
    if args.card in ['registration','storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' Canonical isolated registration preserves the rooted order and has exactly the enlarged-universe fresh history, deriving the never-hit end cell and at most two extra nodes, including the singleton-root split. Actual constant-length member-link insertion and owner assignment preserve all indexed member lists; the old joint model derives the fresh owner key is absent. These are semantic/local-splice components, not a composed cached registration program.'
        progress['missing'][0]='Full stored certificate/outer-order registration, actual cached-end initialization and suffix-sensitive repair, and growing-universe dispatcher sequences. Canonical history growth and the member splice are checked; no cache/output postcondition is assumed.'
    if args.card in ['storedregistration','cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']=progress['component_scope'].replace('These are semantic/local-splice components, not a composed cached registration program.','Those semantic and member components are used by the stored registration step below.')
        progress['component_scope']+=' The actual cached registration now composes member/outer links, certificate root event, cell/done indices and registered count, deriving the full enlarged-universe graph model and returned cache in both cases. Its input Cache is an explicit OLD representation invariant (rightmost cell with positive slot, or singleton done root); initializing it and repairing it after active updates are not yet verified. Selected charges are at most 15/64/69 for partition/registration/graph installation, not complete RAM or expected time.'
        progress['missing'][0]='Instantiate the old Cache invariant from actual initialization and active suffix-sensitive repair, then compose growing-universe mixed histories. The stored registration step is checked under that explicit old-state hypothesis; this does not close the unconditional pipeline.'
    if args.card in ['cacheinit','prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']=progress['component_scope'].replace('initializing it and repairing it after active updates are not yet verified.','its initialization is now derived below, while active-update repair remains open.')
        progress['component_scope']+=' The computed initializer locates the root through actual done/parent indices, derives at most |V|+2 right-child reads from replay passivity, and obtains the cache without an external cache/height/positive-slot contract. A reserved zero empty end cell is normalized by the existing verified one-leaf collapse. The same initialized state supports actual finite isolated registration blocks with selected charge at most 71*k+1; selected initialization charge is at most 1024*initialWork.'
        progress['missing'][0]='Actual pre-cut ancestor/post-resume cache repair, retained-address/rightmost-path correctness and suffix-event walk charges, then arbitrary growing-universe mixed arc histories. Initialization and isolated registration blocks no longer require an external cache hypothesis.'
    if args.card in ['prefixframe','cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']+=' The SAME complete CircularRawUpdate now preserves the full stored record of every old branch whose event time precedes the edit boundary, including parent, birth and both child addresses. This follows through actual reconstructed-group cut, four-case boundary surgery, pop, grouped refinement and stored continuation from the old graph/certificate representation and adjacency input laws. A desired retained frame or next-state invariant is not a caller hypothesis.'
        progress['missing'][0]='Actual saved-ancestor ascent, retained rightmost-path and post-resume cache repair, with suffix-event charges, then arbitrary growing-universe mixed arc histories. Full earlier-branch record preservation through the actual update is now checked; path placement and walk charges remain open.'
    if args.card in ['cacherepair','growing','interfaces','verifier','recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress['component_scope']=progress['component_scope'].replace(
            'its initialization is now derived below, while active-update repair remains open.',
            'its initialization and active-update repair are now derived below.')
        progress['component_scope']+=' The actual cached repair ascends stored parent/birth fields, runs the SAME CircularRawUpdate, descends the new heap from the computed saved handle and applies the checked local normalization. Actual prefix-field preservation plus common-prefix replay derive its placement on the new rightmost path and its suffix-sized subtree. The full new cached graph model follows with no supplied path, new cache or scan bound. Up/down reads are at most old/new suffix length plus two, and the composed selected charge is at most 2048*suffixWork or 4096*(s+D_out,new+D_in,new). Finite walk fuel is computed from the registered count. These charges still exclude the remaining full RAM and probabilistic accounting.'
        progress['missing'][0]='Compose computed initialization, cached registration and the inert/active dispatcher into arbitrary finite growing-universe mixed histories. Active cache repair, rightmost-path placement and actual suffix-event walk charges are now checked.'
    if args.card=='growing':
        progress['component_scope']+=' The actual endpoint guard uses stored leaf-index lookup, whose tracked-vertex characterization is proved from the full certificate representation. A finite graph-support invariant derives fresh isolation and successive closure. Registration composes both insertion endpoints (including equal labels); absent-endpoint deletion is inert. The cached frontend retains the cache on inert edits and is definitionally the SAME checked repair on active edits. From actual computed initialization, arbitrary finite standalone-registration/insertion/deletion actions have an actual unique execution and every execution has the derived final joint cached graph model, enlarged-universe uniqueness and graph support. Ghost order/universe witnesses do not select a different endpoint program; no desired next-state invariant or terminating run is a caller law.'
        progress['missing']=progress['missing'][1:]
    if args.card=='interfaces':
        progress.update(status='in_progress_projection_component_concatenation_checked_verifier_cost_and_component_accounting_open',
            obligation_ids=['S01.model','S01.concepts','S02.correct','S02.termination','S02.interfaces','S03.cost','S03.maintenance'],
            component_scope='Initialized growing cached LexBFS correctness/termination and the prior selected-charge, pointer, rank and cache components remain checked. The actual three-pass implicit slice projection now has exact-output equivalence and a complete fixed-field record-operation allowance of 384*certificate_nodes, with intervals representing the exact ordered nearest-inclusion hierarchy. Component concatenation and arbitrary component order are checked, including the empty graph. The candidate certificate verifier is freshly checked on the paper-stated supplied replay-valid-order domain; its selected counters are not a full RAM bound. A path-family theorem refutes charging from-scratch whole-component rebuilding to the rooted suffix budget; the manuscript separates those costs. No Python/interpreter/ABI/host-allocation verification is required.',
            missing=['S02.interfaces: full verifier/recovery RAM normalization on the supplied-valid-order domain; corrected component discovery/registry/rebuilding accounting.',
                     'S01.model/S03: remaining graph primitive families, complete same-program operation composition and global finite-word/address convention.',
                     'S04: exact dictionary expectation lift and covered modeled simultaneous workspace.',
                     'S05-S07: corrected ordinary BFS algorithms, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'])
    if args.card=='verifier':
        progress.update(updated_date='2026-11-14',
            status='in_progress_verifier_surrounding_words_and_recoveries_checked_shared_recording_cost_open',
            obligation_ids=['S01.model','S02.correct','S02.termination','S02.interfaces','S03.cost','S03.maintenance'],
            component_scope='The initialized growing cached LexBFS pipeline, projection, component concatenation and prior claim closures remain checked. The new costed verifier stages count all candidate conversion, bag/tree comparison, identity checks, complete leaf/rest key/value checks, expected-map construction and residue counting work. Exact acceptance agrees with CandidateCertificate.check using its actual NamedVerifier.record output. Surrounding scalar/record word operations plus dictionary requests are at most 65536*(K+2)*(n+m+1) under the stated input-size promise. Canonical graph recording is explicitly outside that meter, and dictionary requests are not expected time. Successful acceptance directly implies correct recovered order (512*nodes), any specified-time partition (2048*stored_weight) and exact slice hierarchy (384*nodes). Order and fringe recovery have proved zero dictionary requests. No desired output, invariant, terminating run or total-cost contract is supplied.',
            missing=['Shared S03 static recording dependency for LEX:prop:verify and LEX:thm:complexity: actual initialization, named focus, pop, grouped refinement, replay and heap extraction need complete word/request accounting; then compose with the checked surrounding meter. No independent alleged-order recognition or backend proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S01.model/S03: remaining dynamic graph primitive families, complete same-program operation composition and global finite-word/address convention.',
                     'S04: exact standard dictionary expectation lift and covered modeled simultaneous workspace.',
                     'S05-S07: corrected ordinary BFS algorithms, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['new_declarations_proved_in_this_card']=receipt['new_verifier_declarations']
    if args.card in ['recording','suffixclients','storedcomposition','activegraph','allentry']:
        progress.update(updated_date='2026-11-14',
            status='in_progress_complete_static_recording_and_verifier_client_bound_checked_expectation_and_dynamic_costs_open',
            obligation_ids=['S01.model','S02.interfaces','S03.cost','S03.maintenance'],
            component_scope='Actual closed linked edits, member transfer/seeding/focus/pop, certificate edits and grouped refinement now have complete scalar/control/record-word and indexed-request meters with exact reference-result equality. Grouping derives key uniqueness and bucket mass from the computed accumulator and pays every reversal. Actual root initialization, named stored replay, graph measurement and heap/member extraction compose into canonical recording with at most 2097152*(n+m+1) word/request units. A universal same-program extraction normalization justifies using its old counter; no cheap extraction or desired next state is assumed. The SAME whole certificate verifier now includes recording and has exact full acceptance plus at most 4194304*(K+1)*(n+m+1) client units under the stated input-size promise, directly supplying all accepted-certificate recoveries. The previous recording non-composition is closed at the client-operation level. Dictionary internal expected time, remaining dynamic update operations and model space are still open.',
            missing=['S04 expectation dependency for LEX:prop:verify and LEX:thm:complexity: instantiate/justify the standard dictionary cost law under the exact seed/client and per-call versus amortized quantifiers, then lift the same client execution. Unit request counts are not expectation.',
                     'S03 remaining dynamic costs: normalize actual suffix walk/cut/reclamation, boundary/seeding, leaf/index maintenance, order/auxiliary/tree/boundary/registration operations and compose with the checked growing pipeline. Reuse the checked indexed replay/grouping clients; do not redo static recording.',
                     'S01.model/S04: global finite-word/address convention and covered simultaneous modeled workspace.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS algorithms, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            checked_paper_subclauses=receipt['checked_paper_subclauses'],
            new_declarations_proved_in_this_card=receipt['new_recording_declarations'])
    if args.card in ['suffixclients','storedcomposition','activegraph','allentry']:
        progress.update(status='in_progress_resumed_suffix_reclamation_client_bounds_checked_remaining_dynamic_composition_open',
            obligation_ids=['S03.cost','S03.maintenance'],
            component_scope=progress['component_scope']+' The actual resumed LeafCompletion search now has exact returned-state/output equality and full client volume at most 8388608*(remaining_vertices+outgoing_degree_mass+incoming_degree_mass+1), deriving correctness, coverage and the joint model from the old graph invariant and sufficient fuel. Incoming tests, done-leaf maintenance, graph-row lookup, indexed pop and actual grouped refinement are included. Actual subtree reclamation universally normalizes every executed branch and clears precisely node/cell/done indices with volume at most 512*handles+64. Leaf-handle preparation, actual partition draining and cut-row collection also have exact output and complete operation normalization. No desired scan count or new invariant is supplied.',
            new_declarations_proved_in_this_card=receipt['new_suffix_client_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][1]='S03 remaining dynamic composition: actual memoized fringe walk/group reconstruction, boundary discovery/surgery/seeding and complete StoredExecutable.update composition; then remaining outer order/auxiliary/tree/boundary/registration operations and growing pipeline. Reuse the checked resumed search, reclamation and cut preparation clients. Do not redo static recording or host-runtime verification.'
    if args.card in ['storedcomposition','activegraph','allentry']:
        progress.update(status='in_progress_stored_certificate_suffix_client_composition_checked_outer_graph_expectation_space_open',
            obligation_ids=['S02.correct','S03.cost','S03.maintenance'],
            component_scope=progress['component_scope']+' The actual memoized fringe, all four boundary corrections, ordered row replacement and named seeding now feed the SAME costed resumed search in one stored certificate update. Each stage has universal exact-result operation normalization. From the old graph/certificate model, correct input enumeration and new adjacency laws, update_correct_client_bound derives rooted order, terminal coverage, the full leaf/certificate model and certificate size, plus at most 8589934592*(s+D_out,new+D_in,new) word/plain-request units. Old events are bounded from actual replay and old degrees eliminated. A fresh marked set over indexed old positions realizes visited state throughout continuation with at most two plain queries and one mark update; conservative request substitution pays for it without a prefix scan. No grouped fringe, correct next state or total-cost contract is supplied.',
            new_declarations_proved_in_this_card=receipt['new_stored_composition_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],
            closed_claim_ids=[c['id'] for c in closures],closes_full_paper_claim=bool(closures))
        progress['missing'][1]='S03 outer growing graph composition: actual suffix/residue enumeration, global order replacement, parent/level/child/boundary maintenance, cache walks and registration/inert/active entry costs must compose with the checked stored certificate updater. Reuse its same-result suffix/new-degree client bound; do not reopen memoized fringe, four-case boundary or resumed-search composition. No host-runtime verification is required.'
    if args.card in ['activegraph','allentry']:
        progress.update(status='in_progress_complete_active_cached_graph_client_bound_checked_all_entry_expectation_space_open',
            obligation_ids=['S01.model','S03.cost','S03.maintenance'],
            component_scope=progress['component_scope']+' The SAME cached active graph update now includes actual suffix/residue enumeration, cut/append/position/rank edits, closed indexed child-list operations, parent/level/first-hit maintenance, computed cleanup buckets and deletion stream, boundary stack repair and actual cache walks/normalization. Universal exact-result refinements connect every paid loop to the checked correctness pipeline. From the OLD joint model and graph/adjacency input laws, the new whole active client derives the full new cached graph model with at most 36028797018963968*(s+D_out,new+D_in,new) word/plain-request units. Indexed row access is explicitly two/three requests for reads/updates; visited and level views have proved realization laws. These loose constants are proof normalizations, not latency claims. No Python/interpreter/ABI/host-allocation proof is required.',
            missing=['S03 all-entry cost composition: actual initialization, isolated endpoint registration, membership/inert dispatch and mathematical graph/adjacency edits must compose with the checked whole active client. Active suffix enumeration, certificate update, tree/boundary/cache maintenance are finished at client-operation level; do not reopen them.',
                     'S04: justify the standard dictionary law with exact seed/client and per-call versus amortized quantifiers, then lift the SAME execution. Plain request counts are not expected time.',
                     'S01.model/S04: finite-history word/address ranges and simultaneous modeled storage, including reclaiming or bounding inactive link/index records. Live certificate size alone is insufficient; no host allocator or ABI proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            new_declarations_proved_in_this_card=receipt['new_active_graph_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if args.card=='allentry':
        progress.update(status='in_progress_all_entry_initialized_growing_client_bounds_checked_expectation_word_space_open',
            obligation_ids=['S01.model','S03.cost','S03.maintenance'],
            component_scope='The SAME initialized growing LexBFS client composes the checked stored certificate, actual suffix/tree/boundary/cache maintenance, static verifier and concrete graph interface. The actual AUTOMATIC cached initializer now has exact result refinement, the full initial model and at most 4398046511104*initialWork word/request units; it does not receive a valid order. Stored isolated registration, both cached cases, member/outer links, certificate/done indices, membership and endpoint guards have complete constant client meters. Actual endpoint preparation and inert/active dispatch compose with the accepted active updater. From actual initialization, every valid finite growing stream has a derived execution/final invariant. Actual indexed graph edits compose into the joint entry and full finite bound, at most 2305843009213693952*(initialWork+sum of actual step budgets+1). Next models and terminating runs are derived, not caller contracts. The graph ADT has checked constant two-row edits and explicit head/next/payload cursor laws; row traversal has exact represented output and degree-linear work, and the edited graph derives the actual successor/predecessor input laws. Dictionary expectation, finite-history word/address ranges and modeled simultaneous space remain open. No Python/interpreter/ABI/compiler/host-allocation proof is required.',
            missing=['S04 expectation: justify the standard dictionary law with exact seed/client, conditioning and per-call versus amortized quantifiers, then lift the SAME initialized growing execution and complete static verifier. Client request counts do not prove expected time.',
                     'S01.model/S04: finite-history word/address ranges and simultaneous modeled storage, including reclaiming or bounding inactive link/index records. Live certificate size alone is insufficient; no host allocator/ABI proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            new_declarations_proved_in_this_card=receipt['new_all_entry_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if audit_phase in ['hashmean','linearresize']:
        progress.update(status='in_progress_concrete_retained_seed_dictionary_means_checked_dynamic_resize_trace_word_space_open',
            obligation_ids=['S01.model','S03.cost','S03.maintenance','S04.expectation'],
            component_scope='The complete initialized growing LexBFS client and static verifier remain checked. The new S04 dependency isolates the pure number theory without importing the former backend closure. The concrete odd multiply-shift family now derives its uniform factor-two collision count. Actual separate-chaining get/put/erase reads only the selected chain, has exact semantics and a full word meter; its uniform mean is at most 4096 on the explicit bounded-load word-key domain. Actual histories retain ONE seed, preserve word/key invariants and have seed-independent semantic replies. Their full mean is at most 8192*(requests+1), and actual head-array clearing composes into 16384*(capacity+requests+1). No collision, expected-cost or next-state theorem is a caller structure field. The seed is uniform and the logical request stream is independent of it; this is not a timing-conditioned or adaptive timing-adversary theorem. The fixed-capacity load domain is explicit and is not yet a derived dynamic resizing policy. This is real primitive probability evidence, not the whole suffix-sensitive expected-time theorem.',
            missing=['S04 expectation: derive dynamic growth/shrink/load and rebuilding costs under the exact per-call versus amortized quantifiers, then connect the SAME actual LexBFS/verifier request sequence and word encoding to the concrete dictionary execution. Do not rerun the checked active/all-entry loops or replace these missing instantiations with a total-cost field.',
                     'S01.model/S04: finite-history word/address ranges and simultaneous modeled storage, including inactive link/index records and required transient/rebuilding storage. No host allocator/ABI proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            new_declarations_proved_in_this_card=receipt['new_hash_mean_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if audit_phase=='linearresize':
        progress.update(status='in_progress_local_linear_hash_resize_checked_request_composition_word_space_open',
            obligation_ids=['S01.model','S03.cost','S03.maintenance','S04.expectation'],
            component_scope='The complete initialized growing LexBFS and static-verifier clients remain checked. The new S04 dependency derives both concrete affine-hash pair and fixed-bucket uniform laws. A constant-control bidirectional cursor routes exactly one parent/child bucket change. Actual closed split/merge programs preserve unordered bucket contents and pay all scans, reconstruction, head clearing/retirement and control. The numeric one-change policy derives capacity=max(1,new count) and bounded load, and its SAME local repair has full uniform per-resize mean at most 4096. This is a per-resize result, not an amortized whole-table rebuild. Actual old plus reconstructed split chains contain at most twice the semantic entries. Input post-request rows and a correct changed count must next be derived from actual get/put/erase; this local procedure does not already establish that composition. The random choices are retained and the semantic stream/counts are seed-independent; expectation is not conditioned on timing. No desired total algorithm cost, next cursor/row invariant or scan multiplicity is a caller contract. Whole-paper expected time and space remain open; Python/interpreter/compiler/ABI/host allocation are excluded.',
            missing=['S04 expectation: compose actual get/put/erase with the checked local resize, deriving its post-request rows and live counter from dictionary replies. Lift the SAME retained-seed finite history and the complete LexBFS/verifier encoded request execution; do not redo cursor routing, fixed-bucket probability or checked graph loops.',
                     'S01.model/S04: finite-history word/address ranges and simultaneous modeled storage, including inactive link/index records and transient/rebuilding storage. The local head/chain bounds do not close whole-algorithm space. No host allocator/ABI proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            new_declarations_proved_in_this_card=receipt['new_linear_resize_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_dynamic_dictionary_initialized_histories_checked_full_clients_word_space_open',
            obligation_ids=['S01.model','S03.cost','S03.maintenance','S04.expectation'],
            component_scope='The complete initialized growing LexBFS and static-verifier clients remain checked. The new S04 dependency composes actual affine dynamic dictionary get/put/erase with the SAME verified local resizer. Unordered physical rows have proved semantic lookup replies. Actual selected-chain probes derive changed live counts and post-request rows; the resizer then derives the new cursor, load and represented contents. The complete same-request mean is at most 65536 word operations. Actual one-head initialization and tail-iterative histories preserve every model field and have uniform mean at most 262144*(requests+1), retaining ONE multiplier/offset pair. The history derives seed-independent counters/cursor schedules, uses no runtime answer/state log, and does not require independent costs at different calls. Its explicit numeric finite-word domain is width>=2 and every semantic count<2^(width-2); load and next-state correctness are derived rather than assumed. The mean is unconditioned and the semantic stream cannot inspect hidden-seed timing/layout. This is a concrete standalone dictionary law, not yet the full LexBFS/verifier request lift or whole-paper expected-time theorem. No Python/interpreter/compiler/ABI/host-allocation proof is required.',
            missing=['S04 expectation: instantiate the SAME full initialized LexBFS/static-verifier encoded request execution in this checked concrete dynamic dictionary. Derive key/value encoding, matching logical table transitions and seed-independent graph iteration, then lift actual word/request multiplicities to active, inert, registration-block, global and verifier expectations. Do not redo completed dictionary/count/cursor/probability/history loops or assume a desired total expected-cost field.',
                     'S01.model/S04: global finite-history word/address ranges and the actual paper execution instantiation of the numeric dictionary word domain; simultaneous modeled storage including inactive link/index records, transient chains, scratch and reclamation. The local dictionary result does not close whole-algorithm space. No host allocator/ABI proof is required.',
                     'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                     'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                     'S08: reconcile every literal claim and perform final whole-required-source kernel acceptance.'],
            closed_claim_ids=[],closes_full_paper_claim=False,
            new_declarations_proved_in_this_card=receipt['new_dictionary_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_finite_child_clients_and_same_seed_segments_checked_full_callers_word_space_open',
            component_scope='Concrete bounded tagged child-index/head/count fields now refine the actual source reads, indexed writes and empty-owner initialization; the latter derives its old empty-row premise from existing ownership. One physical get/edit is within the source two/three-request allowances. The SAME programs have full retained-seed word means. A numeric record-count/request-length margin derives segment safety; an actual initialized prefix supplies the prior state and common cursor, with the same seed and zero ghost cost. This proves local client and per-segment dependencies, not all higher callers, full-paper expectations or simultaneous storage. Python/interpreter/compiler/ABI/host allocation remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_word_client_declarations'],
            missing=['S04 expectation: encode the remaining logical fields/primitives and derive request observations for their actual higher callers, including seed-independent graph order. Compose SAME initialized growing LexBFS/static-verifier executions to derive exact active/inert/registration/global/verifier expectations. Reuse the now checked child clients and retained-seed segment law; do not redo their loops or assume a desired total cost.',
                'S01.model/S04: instantiate global finite-history key/value/address ranges and numeric word margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator/ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim remains refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_reply_driven_composition_actual_position_expectation_checked_other_callers_word_space_open',
            component_scope='The generic concrete dictionary client now follows actual replies, derives branch/control agreement and final semantics, and has a full retained-seed word mean from computed scalar/request work. Its actual-prior-state segment is instantiated from initialization. The deferred suffix position writes/deletion clears now refine the SAME PaperLexCore.update position field, have exact source meters, preserve other field tags and have derived O(s+1) expected word cost on an explicit numeric word/key/record domain. No supplied desired trace, next invariant, total cost or independent per-call costs. This is one complete update stage, not all remaining callers, global word instantiation or whole-algorithm space. Python/compiler/interpreter/ABI/host allocation remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_request_composition_declarations'],
            missing=['S04 expectation: instantiate the remaining source primitives and actual higher callers (recording/search/tree/graph/registration/cache), deriving source scalar work, computed calls and seed-independent graph order. Reuse the now checked generic reply-driven sequencing and SAME deferred position stage; compose full initialized LexBFS/static-verifier executions and exact active/inert/registration/global/verifier expectations.',
                'S01.model/S04: instantiate global finite-history key/value/address margins and numeric record domains; prove simultaneous modeled space with inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim remains refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_shared_indexed_list_word_clients_checked_remaining_callers_global_word_space_open',
            component_scope='The shared indexed-list unlink, insertion, move and splice now execute through the checked concrete dictionary with exact source heap and scalar/request meters. Absent entries preserve the actual self-link or fixed-sentinel defaults; initialization needs no artificial default scan. Each edit derives numeric pointer closure and local word ranges. A concrete shift/mask parity codec connects actual sum-address member heaps to the SAME programs. The complete retained-seed mean is uniformly at most 4194304 word operations, with input numeric record/word bounds, not a desired cost or next-state contract. Generic request sequencing preserves all semantic fields and meters. This closes the local list-primitive dependency, not all owner guards, recording/tree/graph/cache callers, global word instantiation or whole-algorithm space. Python/interpreter/compiler/ABI/host allocation remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_indexed_word_declarations'],
            missing=['S04 expectation: instantiate actual owner guards/updates, recording/search/tree/graph/registration/cache callers using the checked dictionary, request sequencing, child/position and indexed-list clients. Derive exact source operation volume and seed-independent graph order, then full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Do not redo completed hash, indexed-list or generic sequencing proofs.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins, then simultaneous modeled storage with inactive records, transient chains, scratch and reclamation. No host allocator/ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the old suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_guarded_member_edits_transfer_seeding_checked_outer_higher_callers_word_space_open',
            component_scope='The SAME concrete dictionary now holds represented member links and owners, with proved disjoint frames. Actual owner-dependent move/erase/insert/prepend guards, including absent and same-owner cases, derive exact source states and word/request meters, numeric closure and word domains. The actual encoded empty test has the exact source answer. Finite transfer/seeding programs are tied to the existing PaperRecordingCells loops, derive their final joint model and exact meters, and have complete retained-seed mean O(input length+1). Member programs preserve outer-list fields. No desired next state, trace, cost or independent call costs are supplied. This closes the local guarded-member/loop dependency, not the remaining outer split/append or higher callers, global numeric word instantiation or simultaneous space. Python/interpreter/compiler/ABI/host allocation remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_member_word_declarations'],
            missing=['S04 expectation: compose actual outer split/append with checked member transfer/seeding and the encoded empty test, then remaining recording/search/tree/graph/registration/cache callers. Derive source operation volume and seed-independent graph order, then full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Reuse completed word primitives/guards/loops instead of reopening them.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_outer_split_append_word_means_checked_higher_callers_global_word_space_open',
            component_scope='The SAME dictionary jointly represents actual member links/owners and outer pointers, with derived empty initialization and numeric/word domains. Both field-preservation directions are checked. Actual outer split composes transfer, the returned empty-test branch and outer splice; append-cell composes seeding and outer insertion. Both derive the exact PaperRecordingCells source states and scalar/request meters, numeric closure and complete linear retained-seed word means. No desired output, next invariant, trace or cost is supplied. Remaining higher callers, global word/record margins, simultaneous modeled space and other existing paper exits stay open. Python/interpreter/compiler/ABI/host allocation remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_outer_word_declarations'],
            missing=['S04 expectation: instantiate remaining actual recording/search/tree/graph/registration/cache callers with the completed joint outer/member split/append primitives. Derive source operation volume and seed-independent graph order, then full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Reuse all completed dictionary and word primitives/loops.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_front_clients_word_means_checked_recording_higher_callers_global_word_space_open',
            component_scope='The SAME shared dictionary executes actual peek/pop/named-focus reads and branches. Numeric cell-pointer range follows from empty initialization and all actual outer edits, including split/append; returned cell/vertex bounds are derived from it and member closure. Actual pop and focus derive source answers/states/scalar-request meters and preserve joint representation, numeric closure and cell-pointer range. All three clients have complete retained-seed constant word means on the explicit numeric word/record domain. No desired output, next invariant, trace, termination or cost is supplied. Remaining recording/certificate/search/tree/graph/registration/cache callers, global domains, simultaneous modeled space and other paper exits stay open. Host-runtime/backend verification remains excluded.',
            new_declarations_proved_in_this_card=receipt['new_front_word_declarations'],
            missing=['S04 expectation: instantiate remaining actual recording/certificate/search/tree/graph/registration/cache callers with completed child/position/list/member/outer/front word clients. Derive source operation volume and seed-independent graph order, then full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Reuse completed primitives and loops.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_certificate_and_cell_map_word_means_checked_machine_higher_callers_global_word_space_open',
            component_scope='All certificate variants have a fixed seven-word codec and numeric field bounds. Actual node read/overwrite use seven dictionary requests, derive the represented heap and preserve disjoint fields. Source-order fork/replacement/certificate-pop derive the exact existing source heap/counter, numeric closure and explicit complete field meters; the counter is a bounded scalar register. Actual cell-map read/write/hit/pop derive exact source results, bounds and complete meters. Node and map writes preserve one another and member/outer fields. The SAME clients have complete retained-seed constant word means on the explicit numeric domain. No function-valued payload, correct-next-state, trace, termination or total-cost premise is used. Full machine/higher-client composition, global domains and simultaneous modeled space remain open; host-runtime/backend verification remains excluded.',
            new_declarations_proved_in_this_card=receipt['new_certificate_word_declarations'],
            missing=['S04 expectation: compose actual certificate machine pop/split, recording/replay and remaining search/tree/graph/registration/cache callers using the checked child/position/list/member/outer/front/certificate/cell-map clients. Prove the remaining field-preservation and seed-independent graph-order instantiations, then full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Reuse completed algorithms and primitives.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_machine_loop_word_composition_checked_grouping_higher_callers_global_word_space_open',
            component_scope='Actual member/partition/front paths derive reverse tag-7 frames. A joint partition/certificate/cell-map model lives in the SAME dictionary, with scalar registers. Actual machine pop/split derive bounded map targets, exact source states/registers, numeric closure and explicit complete word/request normalization from the checked clients. The finite grouped split loop derives the SAME source final state and registers, termination, counter/slot growth and complete operation volume linear in group count and actual hit mass. The SAME composed machine steps/loop have complete retained-seed word means on explicit numeric input/record margins. No desired next state, trace, scan multiplicity, termination or total cost is supplied. Actual grouping, full recording/replay and higher callers, global domains, simultaneous modeled space and other paper exits remain open; host-runtime/backend verification stays excluded.',
            new_declarations_proved_in_this_card=receipt['new_machine_word_declarations'],
            missing=['S04 expectation: instantiate actual grouping into the checked finite machine split loop, then recording/replay and remaining search/tree/graph/registration/cache callers using completed clients. Derive seed-independent graph order and full initialized LexBFS/static-verifier and active/inert/registration/global expectations. Reuse the checked composed machine programs and source algorithms.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_actual_computed_grouping_refinement_advance_word_means_checked_higher_callers_word_space_open',
            component_scope='Actual owner collection computes the bounded pair list. Actual scratch grouping resets touched head fields, allocates bounded local records with derived decreasing pointers, accumulates by executed head replies, reverses keys and traverses exactly the computed bucket mass, then clears touched heads and explicitly releases every local record. The SAME word program produces the exact stable source groups with complete linear scalar/request counts and machine-field frames. Those computed groups instantiate the checked machine loop for actual refinement, then actual machine pop composes with that refinement to the SAME source advance. The resulting joint state/registers, numeric invariants, termination and complete linear operation bounds are derived; retained-seed full word means apply to the SAME composed procedures. No desired next state, trace, scan multiplicity, termination or total cost is supplied. Full recording/replay and higher callers, global finite domains, simultaneous modeled space and other paper exits remain open. Host-runtime/backend proofs remain excluded.',
            new_declarations_proved_in_this_card=receipt['new_grouping_word_declarations'],
            missing=['S04 expectation: compose full recording/replay and remaining search/tree/graph/registration/cache callers using completed clients, preserving represented adjacency order and deriving full initialized LexBFS/static-verifier and active/inert/registration/global expectations.',
                'S01.model/S04: instantiate global finite-history key/value/address and numeric record margins; prove simultaneous modeled storage including inactive records, transient chains, scratch and reclamation. No host allocator or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress['new_declarations_proved_in_this_card']=receipt['new_grouping_word_declarations']
    if proof_phase in ['recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(status='in_progress_initialized_named_recording_search_word_mean_checked_extraction_higher_clients_global_word_space_open',
            component_scope='The actual root erase, header construction and member/outer row seeding derive the same source initializer base from empty stores, with numeric invariants, constant registers and complete linear cost. Read-only indexed word-RAM adjacency heads and local linked rows have charged actual traversals and exact row output; graph-input representation/construction/global address and storage instantiation remain explicit. Source named replay projects exactly to its base, and extraction ignores visited by proved equality; no cheap visited lookup or dynamic visited refinement is claimed. Actual focus and computed-group advancement derive source success/rejection and counter/slot growth. Finite named replay and initialized search compose those SAME programs, derive source base results, invariants, termination, complete linear scalar/request work and retained-seed full word means on explicit numeric domains. No desired initial/final model, termination, trace, visit count or total complexity is supplied. Actual recording/extraction/verifier word composition, dynamic higher callers, global domains, simultaneous space and other paper exits remain open; no host-runtime/backend gate.',
            new_declarations_proved_in_this_card=receipt['new_recording_word_declarations'],
            missing=['S04 expectation: compose actual certificate/member extraction and the remaining recorded-verifier surface, then dynamic search/tree/graph/registration/cache callers using completed source algorithms and generic standard-model refinements. Preserve actual graph adjacency order and derive full paper expectations.',
                'S01.model/S04: instantiate graph-input construction and global finite-history key/value/address/record margins; prove simultaneous modeled storage, inactive records, transient scratch and reclamation. No host allocator, Python or ABI proof.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_actual_extraction_word_correctness_linear_cost_mean_checked_full_recording_and_higher_clients_open',
            component_scope='Actual encoded member and seven-field node reads implement the SAME fuelled source extraction, including all rejection branches. Source footprint/shape and slot invariants derive cell encoding bounds. Source root/shape/fuel correctness supplies the actual correct tree and linear visits, yielding complete linear scalar/request bounds and retained-seed full word means on the explicit local numeric domain. No assumed cheap extraction, correct output, total cost or scan multiplicity. Composition with initialized word search, graph measurement and the recorded-verifier surface remains open, as do dynamic higher clients, global domains, simultaneous space and the other existing paper exits. No host-runtime/backend gate.',
            new_declarations_proved_in_this_card=receipt['new_extraction_word_declarations'],
            missing=['S04 expectation: compose actual graph measurement, initialized word search and accepted source-valid extraction into the SAME canonical recording program; then compose the recorded-verifier surface and dynamic higher clients. Derive source invariants, output, complete scalar/request bounds and retained-seed full means from the paper inputs, reusing accepted clients.',
                'S01.model/S04: instantiate global finite-history key/value/address/record margins and simultaneous modeled space, including transient scratch and reclamation. No host allocator, Python, compiler or ABI requirement.',
                'S02.interfaces: corrected additive component discovery/registry/rebuilding accounting; the suffix-only rebuilding claim stays refuted.',
                'S05-S07: corrected ordinary BFS pseudocode, invariants, termination, costs and model storage.',
                'S08: exact literal-claim reconciliation and final whole-required-source kernel acceptance.'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
    if proof_phase in ['recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_same_complete_canonical_recorder_word_mean_checked_verifier_dynamic_global_space_open',
            component_scope='Actual word-RAM graph measurement traverses and counts adjacency rows with exact complete linear work, preserving stores and cursor. Paper graph/replay-valid-order hypotheses derive actual initialized source model, root safety, source bounds and adequate extraction fuels. A structural word-size margin instantiates search numeric conditions. The SAME composed measure/search/extract program returns the exact source canonical tree, deriving correctness, invariant, termination and complete linear scalar/request/retained-seed full word bounds. No desired model, output, total cost, termination or scan multiplicity is supplied. Verifier comparison/cache/map/recovery composition, dynamic higher clients, global finite domains/simultaneous modeled space and other existing paper exits remain open. No host-runtime/backend gate.',
            new_declarations_proved_in_this_card=receipt['new_record_join_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][0]='S04 expectation: compose the actual recorded-verifier comparison/cache/map/recovery surface with the accepted SAME canonical word recorder, then remaining dynamic higher clients. Reuse completed algorithms and standard-model refinements; derive exact acceptance, complete volume and retained-seed full means.'
    if proof_phase in ['verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_actual_multiset_tree_compare_word_mean_checked_full_cache_verifier_dynamic_space_open',
            component_scope='Actual shared-dictionary scratch writes reset every queried key, including duplicates, deriving zero counts from arbitrary old records. Actual reply-driven count construction/decrement loops derive source counts, mass and complete linear meters, with word bounds from input list lengths. The SAME multiset checker decides permutation with multiplicities and has a complete retained-seed linear word mean. Actual simultaneous tree comparison reuses it and request-free ordered-annotation comparison, deriving exact source result/history equivalence and complete linear word/request/mean bounds for bounded-word input fields, without a correct-candidate premise. Identity/complete leaf-rest-null-residue validation and composition with the accepted canonical recorder remain open, as do dynamic higher clients, global domains/simultaneous space and other existing paper exits. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_verifier_word_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][0]='S04 expectation: finish candidate identity and full leaf/rest/null/residue map validation, including scratch-row frames; derive canonical-output and candidate word-field domains, then compose the SAME complete recorded verifier and its retained-seed mean. Reuse accepted multiset/tree clients, recorder and request-free conversions/recoveries. Remaining dynamic higher clients retain their existing exit.'
    if proof_phase in ['verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress['new_declarations_proved_in_this_card']=receipt['new_verifier_word_join_declarations']
        progress['checked_paper_subclauses']=receipt['checked_paper_subclauses']
    if proof_phase in ['verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_actual_map_and_identity_word_mean_checked_nullable_population_full_composition_open',
            component_scope='Actual program write scopes derive count-loop and multiset namespace frames. Finite observed-key erasure, supplied-row installation, complete multiplicity-aware key-set comparison and actual double value lookups compose into the SAME integer-handle map checker; its old expected-map representation is preserved by proved scopes, and its observed map is derived from actual writes without a global-empty-map premise. Source results, missing-versus-present-zero behavior, full linear scalar/request meters and retained-seed means are proved. Actual charged node collection/reset/count build/ID scan gives the SAME candidate identity result and nonzero/unique-ID characterization with complete linear volume and retained-seed mean. No valid-candidate, desired post-map, cost or frame premise supplies these composed client conclusions. Nullable rest encoding, expected-map population, canonical field bounds and final recorded-checker composition remain open, as do dynamic/global-space and other paper exits. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_verifier_maps_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][0]='S04 expectation: instantiate missing/null/target rest-value encoding, actual candidate expected-map population and leaf/rest/residue cache validation; derive canonical-output and candidate field domains, then compose SAME full record/compare/cache checker and its retained-seed mean. Reuse accepted namespace/map/identity/count/tree/recording clients and request-free conversions/recoveries. Dynamic higher clients retain their existing exit.'
    if proof_phase in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_complete_cache_validator_word_mean_checked_outer_verifier_dynamic_space_open',
            component_scope='The SAME complete cache validator now executes charged candidate identity, actual queried-key erasure and expected leaf/rest population, complete supplied leaf and nullable rest map checks, charged residual collection and residue multiplicities. Missing, present null and present targets are distinct. Source expected maps, per-write namespace preservation and the rest-map frame through leaf checking are derived from actual programs, with arbitrary old scratch and malformed bounded inputs; no accepted-candidate, desired source-map or total-cost premise. Exact source cache-validation result, complete linear scalar/request bounds and retained-seed full mean are proved. Canonical output field domains and final recorder/comparison/cache composition remain open, followed by existing dynamic/global-space/component/ordinary BFS/S08 exits. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_verifier_cache_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][0]='S04 expectation: derive canonical-output word fields from the actual initialized recorder state, reconcile bounded candidate input fields, then compose SAME canonical recorder/simultaneous comparison/complete cache validator with literal recorded-checker acceptance, complete volume and retained-seed full mean. Reuse accepted charged conversions and recoveries. Dynamic higher clients retain their existing exit.'
    if proof_phase in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_complete_recorded_verifier_word_mean_recoveries_checked_dynamic_space_open',
            component_scope='The SAME complete recorded verifier executes initialized canonical recording/extraction, charged candidate conversion, simultaneous comparison and all identity/expected-map/leaf/rest/null/residue validation. Canonical field bounds are derived through mathematical replay and the recorder equivalence. The standard bounded-word input-volume margin derives dictionary room; actual scalar/request counts derive the retained-seed full expected bound. A concrete one-bucket fresh dictionary instantiates initialization. For every seed acceptance is exactly canonical history and full cache validity; successful execution has the checked order, specified-time fringe and slice recoveries. The fixed linear candidate-size promise yields linear graph-volume expectation. No desired output, source-map, cost or scan multiplicity is assumed. Dynamic higher clients, global history word/space, corrected component accounting, ordinary BFS and S08 retain their existing exits. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_verifier_full_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'])
        progress['missing'][0]='LEX:prop:verify literal reconciliation: certify the quadratic explicit-output remark for all intermediate partitions on an actual replay family; do not substitute the existing slice-output witness for partition output. The SAME static verifier acceptance/expected bound/recoveries are composed and need not be reopened. Then compose remaining dynamic higher word clients; global history word/address/space, corrected component, ordinary BFS and S08 exits remain.'
    if proof_phase=='partitionoutput':
        progress['obligation_ids']=list(dict.fromkeys(progress['obligation_ids']+['S02.interfaces','S08.reconcile']))
        progress.update(updated_date='2026-11-14',status='in_progress_verifier_proposition_closed_dynamic_space_ordinary_open',
            component_scope='LEX:prop:verify is reconciled and closed under the explicit standard bounded-word/dictionary model: SAME complete actual verifier acceptance, full retained-seed expected bound under the linear-size promise, concrete initialization, all identity/map/null/residue checks and order/time-fringe/slice recoveries. The last literal output remark is now proved for actual rooted star replay partitions, not substituted slice outputs: prefix mass n-t, total n(n+1)/2, and quadratic bounds including partition/cell headers. Existing dynamic/global history word-space, corrected component, ordinary BFS and S08 exits remain open. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_partition_output_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=['LEX:prop:verify'],closes_full_paper_claim=True)
        progress['missing'][0]='S04 expectation: static verifier proposition is closed; compose the remaining dynamic higher entry clients with actual word dictionary execution, reusing their SAME-result complete client-volume algorithms and the checked request law. Do not reopen recorder/comparison/cache/output-witness proofs. Existing global history domains/space, corrected components, ordinary BFS and S08 exits remain.'
    if proof_phase in ['cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_actual_cache_walk_word_clients_checked_normalization_dynamic_composition_space_open',
            component_scope='Actual reply-driven parent ascent and right descent reuse the proved seven-field node read. Their exact source answers, unchanged logical records, bounded returned handles and complete scalar/request normalizations are derived for every finite proof fuel, including failure. The SAME clients have retained-seed full word means linear in actual source reads. Source cached-update correctness instantiates their paired word multiplicities with the real certificates and the derived 2s+4 read bound. Both walk-entry word encodings and field domains are local input conditions; the source-computed middle update has not yet constructed its corresponding word state. Local cache normalization and remaining dynamic ADTs, SAME whole-update and all-entry word composition, global history words/space, corrected components, ordinary BFS and S08 remain open. The complete verifier proposition remains closed. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_cache_walk_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1 dynamic ADTs: parent/right walk clients and actual-source suffix read instantiation are checked. Next realize local cache normalization and remaining graph/tree/done/visited clients, then construct the active word update so its post-heap encoding supplies the right-walk input invariant. Do not substitute the paired local walk theorem for that missing middle composition. Reuse existing models and complete client meters. Verifier proposition stays closed; D2-D4 and other paper exits remain.'
    if proof_phase in ['cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-14',status='in_progress_cached_walks_and_normalization_word_checked_dynamic_composition_space_open',
            component_scope='The actual cached-leaf normalization word program reads the node reply, fuses redundant node erase/replacement by a proved equality to the original collapse, updates the old zero and fresh cell-map entries and returns the actual next-slot/tip. Exact source-state/answer, input-to-output bounded-word invariants, unrelated-key frames and unchanged partition/visited/done/node-counter fields are proved. Complete costs are at most 2048 scalar words and 16 real requests; the SAME program has full retained-seed mean at most 8388608 units. Source certificate allocation validity is instantiated, and history/cache correctness is joined with that actual program. Fresh-slot word margin and dictionary room remain local input domains; global history domain/space and the active middle word-state bridge remain open. Existing parent/right walk results and all seven whole-claim closures are unchanged. Remaining dynamic graph/tree/done/visited clients, SAME active/all-entry word composition, corrected components, ordinary BFS and S08 remain. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_cache_normalization_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1 dynamic ADTs: actual parent/right walks and source-correct cached-leaf normalization with complete word means are checked. Finish remaining graph/tree/done/visited clients and construct the active middle word state, deriving the new walk-entry heap encoding. Then SAME active/all-entry word composition and global histories/space in D2-D4; corrected components, ordinary BFS and S08 remain. Verifier proposition stays closed. No extra backend or host-runtime gate.'
    if proof_phase in ['rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-15',status='in_progress_actual_indexed_rows_transfers_graph_edits_word_means_checked_dynamic_composition_space_open',
            component_scope='Actual indexed circular-row append/erase and both transfer orders are realized by reply-driven dictionary clients and the existing closed first-order native pointer code. Native RAM heap/payload/frontier components are real model state, never copied heap values or dictionary payloads. Every native pointer expression and touched address is bounded, post-word invariants and intermediate linked models are derived, and cached count room follows from the old row invariant and frontier. Complete edit costs are at most 4096 words and six requests; both transfer orders at most 8256 words and 12 requests. The SAME retained-seed clients have full expected constants, and actual outgoing/incoming edits instantiate the graph model and joint expected bound without seed-independence between the two dictionaries. Existing cache walks/normalization and all seven whole-claim closures are preserved. Row traversal, remaining tree/scalar/visited/done clients, active/all-entry composition, global finite-history domains/space, corrected components, ordinary BFS and S08 remain open. Local frontier and dictionary room are explicit domains. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_indexed_row_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: actual indexed append/erase, both transfer orders and graph outgoing/incoming edits now have complete same-execution word means and derived pointer domains. Finish stored row traversal and remaining tree/scalar/visited/done clients, reusing these operations; then construct the active middle state and derive the new walk-entry encoding. D2-D4, corrected components, ordinary BFS and S08 remain. No packed-field backend is required for native pointer records merely because one exists elsewhere.'
    if proof_phase in ['rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_actual_stored_rows_queries_and_post_edit_neighbor_word_means_checked_dynamic_composition_space_open',
            component_scope='The actual stored row reader uses real head/count replies and native next/payload loads. Exact source output, old-model-derived degree-linear traversal cost, all load-address/output/fuel word domains and read-only logical records are proved. The SAME client has two real dictionary requests and a full retained-seed mean linear in returned degree. Membership/size/first/last queries have exact source answers, bounded output values and full constant means. Edit-then-read composes the actual changed native/dictionary state, derives its model and post-word closure, and charges the SAME execution against updated degree. Actual outputs satisfy the updated edge relation and are duplicate-free. All 579 prior modules and seven whole-claim closures are preserved. Remaining tree/scalar/visited/done clients, active/all-entry composition, global history domains and memory lifetimes/space, corrected components, ordinary BFS and S08 remain open. No host-runtime/backend requirement.',
            new_declarations_proved_in_this_card=receipt['new_stored_row_read_declarations'],checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: actual indexed row edits/transfers, membership/size/first/last queries, stored traversal and edit-then-new-degree neighbor reads now have complete same-execution word means and derived domains. Finish remaining tree/scalar/visited/done clients using native record RAM and existing proved clients; then SAME active/all-entry composition, global finite-history domains and actual memory lifetime/space in D2-D4. Corrected components, ordinary BFS and S08 retain their exits. No additional packed heap backend or host-runtime gate.'
    if proof_phase in ['treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_actual_scalar_flags_and_neighbor_prefix_clients_checked_full_dynamic_composition_space_open',
            component_scope='Actual parent/level/presence/visited/done/boundary scalar requests preserve the full field representation and derive bounded post-fields. Node metadata is the exact scalar projection of original tree add/remove, with full retained-seed constant means; full child-list/tree composition is still open. Actual flag marking/reset loops derive linear complete word/request meters and means, preserving other fields. Actual predecessor scan uses real candidate and best-position replies, has the original source answer, bounded candidates, read-only records and derived linear meters. Stored-neighbor reading and that scan compose on the SAME records with full retained-seed mean in returned degree. All 583 prior module bytes and seven whole-claim closures are preserved. Local scalar increment/record room, bounded position operands and word-width domains remain explicit; global history domains/space and remaining full tree/first-hit/head, active/all-entry, corrected component, ordinary BFS and S08 composition remain open. No host-runtime/backend requirement.',new_declarations_proved_in_this_card=receipt['new_dynamic_scalar_scan_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: finish full child-list/tree metadata composition, reparent/first-hit/head/boundary clients and their actual post-states, reusing accepted row/scalar/flag/prefix clients. Then SAME active/all-entry composition, global history domains and memory lifetimes/model space in D2-D4. Corrected components, ordinary BFS and S08 retain existing exits. A scalar projection does not close the full tree operation. No added host-runtime/backend gate.'
    if proof_phase in ['treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_full_tree_node_edge_joins_checked_remaining_dynamic_composition_space_open',
            component_scope='Full tree node creation/removal and real-root/non-root edge attach/detach now join actual child/root native RAM with scalar dictionary execution. Absent-node empty child rows and the fused initializer identity follow from old ownership/presence. The SAME full procedures derive exact source state, complete post representations, all dictionary models/common cursors, bounded fields and full retained-seed means; the complete related source tree model is preserved. Tables can share their retained seed; mean linearity needs no inter-table independence. Actual client record growth follows from derived request counts. All 587 prior module bytes and seven exact whole-claim closures are preserved. Parent/level/prepare/reparent/assign/cleanup and first-hit/head/boundary joins, SAME active/all-entry composition, global history domains/model space, corrected components, ordinary BFS and S08 remain open. Local frontier/increment/record-room domains remain explicit. No host-runtime/backend requirement.',new_declarations_proved_in_this_card=receipt['new_full_tree_state_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: reuse accepted full node/edge state joins for parent/level/prepare/reparent/assign/cleanup, then lazy first-hit/head/boundary execution and actual post-states. Do not redo node metadata or indexed row implementation. D2/D3 SAME active/all-entry composition and D4 global history domains/space remain open, together with corrected components, ordinary BFS and S08. Keep scalar/grouping tag-8 tables separate; count both. No new backend/ABI gate.'
    if proof_phase in ['treeprepare','treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_full_tree_prepare_query_level_joins_checked_reparent_dynamic_space_open',
            component_scope='Actual raw-parent/root-edge inspection and decoded parent queries have source answers, common post dictionary models/cursors and complete retained-seed means. Coupled level read/write executes on the SAME scalar table and derives full tree representation/native state, word closure, source validity, growth and mean. Full preparation uses actual guard replies to call accepted full node creation, edge detachment or no mutation. It derives the exact original prepared state, complete prepared-tree invariant, all post representations/models/common cursors/native state, bounded fields and full retained-seed mean. Record growth is derived from executed clients and instantiated for nodes, both edge branches and preparation; source frontier growth is proved, and root increment room follows from the old tree model. All 591 prior module bytes and seven whole-claim closures are preserved. Reparent/assign/cleanup, lazy first-hit/head/boundary, SAME active/all-entry, global history domains/model space, corrected components, ordinary BFS and S08 remain open. Local capacity/frontier/key domains are explicit. No host-runtime/backend requirement.',new_declarations_proved_in_this_card=receipt['new_tree_prepare_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: compose full reparent/assign/cleanup using accepted queries, preparation, level and node/edge clients; use derived prepared invariants, actual record growth and frontier bounds to discharge intermediate domains. Then lazy first-hit/head/boundary execution and SAME active/all-entry composition in D2/D3; D4 global domains/model space, corrected components, ordinary BFS and S08 remain. Do not redo row, scalar, node/edge or prepare implementation. No new backend/ABI gate.'
    if proof_phase in ['treecontrol','firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_full_tree_controller_state_cost_composition_checked_remaining_dynamic_space_open',
            component_scope='The SAME full reparent executes preparation, attachment and coupled level read/write on actual returned tables/native state; prepared preconditions and unchanged parent level are derived from the old valid tree. Assign executes actual raw-parent replies and both level-only/reparent branches, with exact original first-hit fields under the original non-root-parent condition. Cleanup executes preparation/removal and derives intermediate leaf safety from the OLD leaf invariant. All three derive exact original source state and semantic correctness, complete post dictionary models/common cursors/representation/native RAM, word closure, actual record growth and full retained-seed expected operation bounds. Intermediate room/frontier/increment domains follow from preceding executed results; final source frontier growth is proved. All 595 prior module bytes and seven whole-claim closures are preserved. Lazy first-hit/head/boundary, SAME active/all-entry, global history domains/model space, corrected components, ordinary BFS and S08 remain open. No host-runtime/backend requirement.',new_declarations_proved_in_this_card=receipt['new_tree_controller_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: full tree queries, node/edge, preparation, level, reparent, assign and leaf-safe cleanup now have SAME-execution state and cost joins. Finish lazy first-hit visitation using position/cutoff tests plus suffix overrides, actual neighbor-state head correction and existing boundary loops; then SAME active/all-entry in D2/D3. D4 global history domains/model space, corrected components, ordinary BFS and S08 remain. Do not redo accepted tree/dictionary clients. No host-runtime/backend gate.'
    if proof_phase in ['firsthitrow','firsthitjoin']:
        progress.update(updated_date='2026-11-16',status='in_progress_lazy_first_hit_full_row_state_cost_join_checked_outer_dynamic_space_open',
            component_scope='Actual lazy visited/hit guards use stored position/cutoff and suffix marks with no retained-prefix materialization. Settled-parent queries use actual raw-parent/root replies and the position at the returned parent. Actual flag writes preserve full tree/native state. The SAME full first-hit step threads queries, accepted full assignment and hit writes, deriving exact original state, source field correctness, validity, pivot presence/level frame, complete post models/cursors/representation/native memory, word closure, record growth and full retained-seed mean. The complete adjacency row iterates actual steps and derives every intermediate invariant/capacity/frontier/increment domain, exact original output, full source row projection, actual growth and degree-linear complete mean. Every candidate is charged; no desired next state, cost, scan multiplicity or fresh-layout independence is assumed. All 598 prior module bytes and seven whole-claim closures are preserved. Outer suffix/marks/reset/stored graph-row join, head/boundary, SAME active/all-entry, global history domains/model space, corrected components, ordinary BFS and S08 remain open. No host-runtime/backend requirement.',new_declarations_proved_in_this_card=receipt['new_first_hit_row_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['missing'][0]='D1: lazy first-hit guards, settled queries, flag writes and SAME full step/adjacency row now derive source correctness, complete post state and retained-seed means. Compose outer suffix pivot marking, actual stored graph-row read and touched-key resets using rooted-order/settled-level invariants; then head/boundary and D2/D3 SAME active/all-entry. D4 global domains/model space, corrected components, ordinary BFS and S08 remain. Reuse accepted tree/row/dictionary clients; no host-runtime/backend gate.'
    if proof_phase=='firsthitjoin':
        progress.update(status='in_progress_typed_query_and_full_lazy_first_hit_row_join_checked_outer_dynamic_space_open',
            new_declarations_proved_in_this_card=receipt['new_first_hit_join_declarations'],
            checked_paper_subclauses=receipt['checked_paper_subclauses'],closed_claim_ids=[],closes_full_paper_claim=False)
        progress['component_scope']+=' Typed position-query interface exposes exact projected reply, complete post state/cursors and concrete full mean; the original six-attempt review and all 17 original target statements/algorithms are checked.'
    if args.record:
        write(HERE/'PROGRESS.json',progress)
    print(json.dumps(dict(status=receipt['status'],new_theorems=len(new_names),
                         audited_theorems=len(names),fresh_imported_kernel=True,whole_paper_verified=False)))


if __name__=='__main__':
    main()
