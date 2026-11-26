"""Generate/check the mathematical ledger and source-bound mathematical closures.

The immutable prior ledger supplies original claim text, statuses and evidence.
The user-approved scope supplies current ownership. Removing an implementation
prerequisite never changes a mathematical claim's evidence. Actual new proofs
are recorded in a separate current-model overlay; legacy receipts stay intact.
"""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import subprocess

ROOT = Path(__file__).resolve().parents[2]


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + '\n').encode('utf-8')


def generate():
    config_path = ROOT/'bfs/PAPER_PROOF_SCOPE.json'
    config = json.loads(config_path.read_text(encoding='utf-8'))
    source = config['legacy_completion_ledger']
    old_bytes = subprocess.check_output(['git', 'show', source['revision'] + ':' + source['path']], cwd=ROOT)
    old = json.loads(old_bytes)
    originals = old['paper_claims']
    assert len(originals) == len({r['id'] for r in originals}) == 112
    ids = {r['id'] for r in originals}
    rounds = json.loads(json.dumps(config['rounds']))
    round_ids = {r['id'] for r in rounds}
    assert len(round_ids) == len(rounds) == 8
    tasks = [t for r in rounds for t in r['obligations']]
    assert len(tasks) == len({t['id'] for t in tasks}) == 17
    for task in tasks:
        assert task['paper_claim_ids'] and set(task['paper_claim_ids']) <= ids, task
        assert task['required_conclusion'] and task['status'] == 'open_no_new_proof_claimed'
    seen = set()
    for r in rounds:
        assert set(r['depends_on']) <= seen, r['id']
        seen.add(r['id'])

    ram_dependencies = {
        'RAM:reachable_api': ['S01.model', 'S03.maintenance'],
        'RAM:mixed_dictionary': ['S03.maintenance'],
        'RAM:erase_reuse': ['S03.maintenance', 'S04.space'],
        'RAM:resize': ['S03.maintenance', 'S04.expectation', 'S04.space'],
        'RAM:hash_family': ['S04.expectation'],
        'RAM:bank_composition': ['S02.correct'],
        'RAM:trace_erasure': ['S02.correct', 'S03.cost'],
        'RAM:full_charge': ['S03.cost'],
        'RAM:peak': ['S04.space', 'S07.space_queries'],
        'RAM:seed_dependence': ['S04.expectation'],
        'RAM:probabilistic_lift': ['S04.expectation'],
        'RAM:final_cost_link': ['S02.correct', 'S03.cost', 'S04.expectation'],
        'RAM:restricted_call_simulation': ['S01.model', 'S02.correct'],
    }

    def classify(c):
        name = c['id']
        if name.startswith('RAM:'):
            return ('supporting_implementation', False, None,
                    'Chosen backend/word-bank formulation is supporting material, not a paper prerequisite. Its necessary mathematical dependency remains mandatory under the listed scope tasks.', ram_dependencies[name])
        if name == 'LEX:complexity:all_state_space':
            return ('stronger_implementation_space', False, None,
                    'This stronger ABI-bank/capacity/every-microstate formulation is not the manuscript certificate/model-record theorem. The actual paper space claim remains mandatory.', ['S04.space'])
        if name == 'BFS:36':
            return ('prototype_conformance_separate', False, None,
                    'Python prototype conformance is outside the requested formalization. Correctness of the corrected Appendix pseudocode remains mandatory.', ['S05.insertion', 'S06.deletion'])
        if name == 'BFS:31':
            return ('refuted_original_retained', False, 'S07',
                    'The false v1 affected-set bound is retained as refuted, not marked proved. Corrected accounting and stronger consequences still need proof.', ['S07.cost'])
        if name in config['superseded_bfs_v1_claims']:
            return ('superseded_original_retained', False, 'S07',
                    config['superseded_bfs_v1_claims'][name], ['S07.cost'])
        if c['kind'] == 'conjecture':
            return ('conjecture_retained_unproved', False, None, 'Do not require or claim a proof of the open conjecture.', [])
        if name.startswith('SCOPE:'):
            return ('separate_nonproof_evidence', False, None,
                    'Literature, experiments, future work and release facts have separate evidence; they are not mathematical proof prerequisites.', [])
        if name.startswith('BFS:'):
            if name == 'BFS:revised:level_access': owner = 'S05'
            elif name.startswith('BFS:revised:'): owner = 'S07'
            else:
                number = int(name.split(':')[1])
                owner = ('S01' if number in {1,2,3,4,5,6,7,9,10} else
                         'S05' if number in {11,14,18,19,20,21,22,23,24,25} else
                         'S06' if number in {12,13,26,27,28,29,30,37} else 'S07')
        elif name.startswith('LEX:context:'): owner = 'S01'
        elif name.startswith('LEX:complexity:'): owner = 'S04'
        elif name.startswith('LEX:extra:'):
            short = name.split(':')[-1]
            owner = ('S02' if short in {'component_updates','mixed_sequences'} else
                     'S03' if short in {'registration','cache','child_index','reclamation','setup','correction_cost','initial_search'} else 'S01')
        elif name in {'LEX:lem:undirected','LEX:lem:levels','LEX:thm:replay','LEX:prop:transp','LEX:prop:sep','LEX:thm:instability','LEX:cor:inplace'}: owner = 'S01'
        elif name in {'LEX:lem:fringe','LEX:lem:events'}: owner = 'S03'
        elif name in {'LEX:lem:size','LEX:thm:complexity'}: owner = 'S04'
        else: owner = 'S02'
        return ('required_mathematics', True, owner,
                'Establish the literal mathematical claim for the paper pseudocode/model, with all hypotheses, invariants, termination and stated costs. Empirical/prototype clauses have separate evidence.', [])

    claims = []
    task_ids = {t['id'] for t in tasks}
    for original in originals:
        c = dict(original)
        legacy_delivery = {k: c.pop(k) for k in ['delivery_round','remaining_obligation','delivery_status'] if k in c}
        kind, required, owner, reason, dependencies = classify(c)
        assert set(dependencies) <= task_ids
        c.update(legacy_delivery=legacy_delivery, scope_class=kind,
                 required_for_paper_formalization=required, paper_round=owner,
                 scope_reason=reason, necessary_mathematical_dependency_retained_under=dependencies,
                 paper_scope_status=('existing_scoped_evidence_requires_exact_model_reconciliation' if required and c['complete'] else 'open' if required else kind))
        for key in ['claim', 'status', 'complete', 'closure_evidence']:
            assert c[key] == original[key], (c['id'], key)
        claims.append(c)
    assert all(not c['required_for_paper_formalization'] or c['paper_round'] in round_ids for c in claims)
    for r in rounds:
        r['paper_claim_ids'] = [c['id'] for c in claims if c['required_for_paper_formalization'] and c['paper_round'] == r['id']]
        r['status'] = 'open_scope_reset_is_not_proof_closure'
    progress_path=ROOT/'bfs/formal/paper/PROGRESS.json'
    progress=None
    closures=[]
    if progress_path.is_file():
        progress=json.loads(progress_path.read_text(encoding='utf-8'))
        evidence_path=ROOT/progress['evidence_path']
        assert hashlib.sha256(evidence_path.read_bytes()).hexdigest()==progress['evidence_sha256']
        evidence=json.loads(evidence_path.read_text(encoding='utf-8'))
        assert evidence['status'] in ['accepted_registered_noninert_core_selected_charge',
                                      'accepted_registered_noninert_core_and_closed_pointer_words',
                                      'accepted_registered_core_pointer_and_bounded_rank_words',
                                      'accepted_registered_core_pointer_rank_and_deferred_position_costs',
                                      'accepted_registered_all_cases_and_initialized_fixed_universe_sequences',
                                      'accepted_isolated_registration_history_and_member_splice',
                                      'accepted_stored_registration_under_explicit_old_cache_invariant',
                                      'accepted_computed_cache_initializer_and_initialized_registration_blocks',
                                      'accepted_actual_stored_update_prefix_branch_frame',
                                      'accepted_suffix_bounded_actual_cache_repair',
                                      'accepted_initialized_growing_cached_graph_histories',
                                      'accepted_record_machine_projection_and_component_counterexample',
                                      'accepted_verifier_surrounding_client_words_and_checked_recoveries',
                                      'accepted_complete_static_recording_and_verifier_client_bounds',
                                      'accepted_actual_suffix_search_and_reclamation_client_bounds',
                                      'accepted_stored_cut_correct_resume_suffix_client_bound',
                                      'accepted_complete_active_cached_graph_client_bound',
                                      'accepted_all_entry_initialized_growing_client_bounds',
                                      'accepted_concrete_retained_seed_dictionary_means',
                                      'accepted_local_linear_hash_resize_correctness_and_means',
                                      'accepted_actual_dynamic_dictionary_initialized_retained_seed_means',
                                      'accepted_finite_child_dictionary_clients_and_retained_seed_segments',
                                      'accepted_reply_driven_client_composition_and_actual_position_expectation',
                                      'accepted_shared_indexed_list_word_refinement_and_expected_bounds',
                                      'accepted_owner_guarded_member_clients_and_linear_batch_expectations',
                                      'accepted_actual_outer_split_append_and_complete_linear_word_means',
                                      'accepted_actual_peek_pop_focus_and_complete_constant_word_means',
                                      'accepted_actual_certificate_records_cell_maps_and_constant_word_means',
                                      'accepted_composed_machine_pop_split_loop_and_complete_word_means',
                                      'accepted_computed_grouping_refinement_advance_and_complete_word_means',
                                      'accepted_initialized_named_recording_search_projection_and_complete_word_means',
                                      'accepted_actual_certificate_extraction_correct_complete_word_and_mean_bounds',
                                      'accepted_actual_canonical_recorder_complete_correctness_word_bounds_and_means',
                                      'accepted_actual_count_reset_multiset_and_tree_comparison_word_means',
                                      'accepted_source_equation_composed_count_multiset_and_tree_word_means',
                                      'accepted_actual_namespace_frames_integer_map_and_identity_word_means',
                                      'accepted_complete_candidate_cache_validation_word_program_and_mean',
                                      'accepted_complete_recorded_verifier_full_word_mean_and_recoveries',
                                      'accepted_verifier_proposition_with_actual_partition_output_witness',
                                      'accepted_actual_cached_walk_word_programs_means_and_source_suffix_instantiation',
                                      'accepted_actual_cached_normalization_word_program_source_frames_and_complete_mean',
                                      'accepted_actual_indexed_row_edits_transfers_native_domains_and_graph_word_means',
                                      'accepted_actual_stored_row_queries_traversal_and_updated_neighbor_word_means',
                                      'accepted_actual_dynamic_scalar_flags_and_stored_neighbor_prefix_scan_means',
                                      'accepted_full_tree_node_edge_state_joins_and_retained_seed_means',
                                      'accepted_tree_queries_level_and_full_preparation_state_cost_joins',
                                      'accepted_full_tree_reparent_assign_cleanup_state_and_cost_composition',
                                      'accepted_lazy_first_hit_full_step_row_state_and_retained_seed_means',
                                      'accepted_typed_position_query_join_and_full_lazy_first_hit_row']
        receipt_path=ROOT/evidence['result_path']
        assert hashlib.sha256(receipt_path.read_bytes()).hexdigest()==evidence['result_sha256']
        assert evidence['fresh_imported_kernel'] and evidence['audit_roots_included']
        current_sources=json.loads((ROOT/'bfs/formal/paper/sources.json').read_text(encoding='utf-8'))
        assert set(evidence['source_sha256'])<=set(current_sources['sources'])
        for module,digest in evidence['source_sha256'].items():
            entry=current_sources['sources'][module]
            assert entry['sha256']==digest
            assert hashlib.sha256((ROOT/'bfs/formal/paper'/entry['path']).read_bytes()).hexdigest()==evidence['source_sha256'][module]
        assert not progress['whole_paper_verified']
        current_closures=evidence.get('closed_mathematical_claims',[])
        subclauses=evidence.get('checked_paper_subclauses',[])
        if subclauses:
            assert evidence['card'] in ['verifier','recording','suffixclients','storedcomposition','activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']
            assert evidence['full_verifier_RAM_cost_complete']==(evidence['card'] in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
            assert not evidence['dictionary_internal_expected_time_verified']
            if evidence['card']=='storedcomposition':
                assert {c['id'] for c in current_closures}=={'LEX:lem:correction'}
                assert current_closures[0]['theorem']=='DynamicLexBFS.PaperStoredComposition.boundary_correct_client_bound'
            else:
                assert [c['id'] for c in current_closures]==(['LEX:prop:verify'] if evidence['card']=='partitionoutput' else [])
            raw_result=json.loads(receipt_path.read_bytes())
            if evidence['card'] in ['recording','suffixclients','storedcomposition','activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['canonical_record_builder_word_request_meter_verified']
                assert evidence['complete_verifier_client_word_request_meter_verified']
                expected={'DynamicLexBFS.PaperRecordedVerifier.'+name for name in
                          ['same_acceptance','correct_client_bound','checked_recoveries']}
            else:
                assert not evidence['canonical_record_builder_word_request_meter_verified']
                expected={'DynamicLexBFS.PaperVerifierSurface.'+name for name in
                          ['same_acceptance','acceptance_and_surrounding_budget','checked_recoveries']}
            if evidence['card'] in ['suffixclients','storedcomposition','activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['resumed_suffix_complete_client_meter_verified']
                assert evidence['reclamation_complete_client_meter_verified']
                assert evidence['cut_preparation_complete_client_meter_verified']
                assert evidence['whole_dynamic_update_client_composition_verified']==(evidence['card'] in ['allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                expected|={'DynamicLexBFS.PaperLeafFinish.correct_client_bound',
                           'DynamicLexBFS.PaperReclaim.clear_correct_client_bound',
                           'DynamicLexBFS.PaperCutPreparation.collect_refines'}
            if evidence['card'] in ['storedcomposition','activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['stored_certificate_update_client_composition_verified']
                assert evidence['actual_fringe_boundary_continuation_composed']
                assert evidence['prefix_view_representation_and_request_law_verified']
                assert evidence['old_events_and_degrees_eliminated_from_stored_client_bound']
                expected|={'DynamicLexBFS.PaperStoredComposition.update_correct_client_bound',
                           'DynamicLexBFS.PaperBoundaryRebuild.rebuild_refines',
                           'DynamicLexBFS.PaperPrefixView.finish_represents'}
            if evidence['card'] in ['activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert [c['id'] for c in current_closures]==(['LEX:prop:verify'] if evidence['card']=='partitionoutput' else [])
                assert evidence['active_graph_client_composition_verified']
                assert evidence['active_cached_graph_client_composition_verified']
                assert evidence['actual_suffix_residue_enumeration_and_cleanup_computed']
                assert evidence['closed_child_pointer_word_clients_reused']
                assert evidence['nested_row_and_parent_level_view_laws_verified']
                assert evidence['complete_initialization_registration_inert_cost_composition_verified']==(evidence['card'] in ['allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert not evidence['graph_primitive_costs_complete']
                expected|={'DynamicLexBFS.PaperActiveGraph.correct_client_bound',
                           'DynamicLexBFS.PaperActiveCache.correct_client_bound',
                           'DynamicLexBFS.PaperChildIndex.index_request_counts',
                           'DynamicLexBFS.PaperFirstHit.run_represents'}
            if evidence['card'] in ['allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['automatic_initializer_complete_client_meter_verified']
                assert evidence['stored_registration_and_endpoint_guards_complete_client_meter_verified']
                assert evidence['all_entry_client_composition_verified']
                assert evidence['initialized_finite_growing_client_executions_verified']
                assert evidence['indexed_graph_edit_and_cursor_laws_verified']
                assert evidence['indexed_graph_edits_composed_in_finite_client_bound_verified']
                expected|={'DynamicLexBFS.PaperInitialization.correct_client_bound',
                           'DynamicLexBFS.PaperRegistrationProgram.grow_correct_client',
                           'DynamicLexBFS.PaperEntryProgram.idle_bound',
                           'DynamicLexBFS.PaperAllEntry.arc_correct_client',
                           'DynamicLexBFS.PaperAllEntry.initialized_joint_run',
                           'DynamicLexBFS.PaperGraphIndex.edit_correct_bound',
                           'DynamicLexBFS.PaperGraphRead.row_correct_bound',
                           'DynamicLexBFS.PaperAllEntry.graph_arc_correct_client',
                           'DynamicLexBFS.PaperGraphRead.edited_inputs'}
            if evidence['card'] in ['hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['pure_hash_math_extraction_verified','concrete_multiply_shift_collision_law_verified',
                             'concrete_chained_dictionary_semantics_and_complete_word_meter_verified',
                             'fixed_capacity_actual_request_mean_verified','retained_seed_actual_history_mean_verified',
                             'semantic_replies_seed_independent_verified','initial_head_array_clearing_paid_verified']:
                    assert evidence[flag]
                assert evidence['dynamic_resize_probability_and_cost_instantiated']==(evidence['card'] in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert not evidence['full_paper_client_dictionary_trace_instantiated']
                assert not evidence['full_expected_runtime_proved']
                extraction_path=ROOT/evidence['hash_math_extraction_path']
                assert hashlib.sha256(extraction_path.read_bytes()).hexdigest()==evidence['hash_math_extraction_sha256']
                extraction=json.loads(extraction_path.read_bytes())
                for item in extraction['sources']:
                    assert hashlib.sha256((ROOT/item['original']).read_bytes()).hexdigest()==item['original_sha256']
                    assert hashlib.sha256((ROOT/item['extracted']).read_bytes()).hexdigest()==item['extracted_sha256']
                expected|={'DynamicLexBFS.PaperHashUniversal.uniform_collision_factor_two',
                           'DynamicLexBFS.PaperHashChain.step_correct',
                           'DynamicLexBFS.PaperHashMean.step_mean',
                           'DynamicLexBFS.PaperHashHistory.run_correct',
                           'DynamicLexBFS.PaperHashHistory.answers_seed_independent',
                           'DynamicLexBFS.PaperHashHistory.run_mean',
                           'DynamicLexBFS.PaperHashHistory.initialized_correct_mean'}
            if evidence['card'] in ['linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['proof_phase']==('linearrows' if evidence['card']=='linearresize' else evidence['card'])
                assert evidence['original_programs_and_theorem_statements_unchanged_after_strategy_review']
                review_path=ROOT/evidence['six_attempt_review_path']
                assert hashlib.sha256(review_path.read_bytes()).hexdigest()==evidence['six_attempt_review_sha256']
                for flag in ['concrete_affine_hash_pair_and_fixed_bucket_laws_verified',
                             'constant_control_bidirectional_cursor_and_local_routing_verified',
                             'actual_one_bucket_split_merge_representation_and_full_words_verified',
                             'numeric_one_change_capacity_and_load_policy_derived',
                             'per_resize_expected_constant_verified','split_chain_transient_records_bound_verified']:
                    assert evidence[flag]
                assert evidence['actual_dictionary_request_resize_composition_verified']==(evidence['card'] in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert evidence['affine_dictionary_request_history_verified']==(evidence['card'] in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert evidence['local_resize_word_address_domain_verified']
                expected.add('DynamicLexBFS.PaperLinearPolicy.local_word_ranges')
                assert evidence['dynamic_resize_probability_and_cost_instantiated']==(evidence['card'] in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert not evidence['full_paper_client_dictionary_trace_instantiated']
                assert not evidence['full_expected_runtime_proved']
                expected|={'DynamicLexBFS.PaperLinearCursor.grow_route', 'DynamicLexBFS.PaperLinearPolicy.repair_word_domain_mean', 'DynamicLexBFS.PaperAffineHash.fixed_bucket', 'DynamicLexBFS.PaperLinearResize.split_correct', 'DynamicLexBFS.PaperLinearPolicy.split_chain_records', 'DynamicLexBFS.PaperLinearResize.merge_correct', 'DynamicLexBFS.PaperLinearPolicy.choose_capacity', 'DynamicLexBFS.PaperAffineHash.pair_mean'}
            if evidence['card'] in ['dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['unordered_rows_actual_lookup_reply_verified','actual_request_counter_and_post_rows_derived',
                             'actual_dictionary_request_resize_composition_verified','concrete_dynamic_dictionary_operation_law_verified',
                             'affine_dictionary_request_history_verified','dynamic_resize_probability_and_cost_instantiated',
                             'semantic_reply_counter_and_cursor_seed_independence_verified',
                             'actual_tail_iterative_initialized_dictionary_history_verified']:
                    assert evidence[flag]
                assert not evidence['history_retains_runtime_answer_or_state_log']
                assert not evidence['full_paper_client_dictionary_trace_instantiated']
                assert not evidence['full_paper_word_and_address_ranges_verified']
                assert not evidence['whole_algorithm_peak_space_verified']
                assert not evidence['full_expected_runtime_proved']
                expected|={'DynamicLexBFS.PaperLinearHistory.initialized_correct_mean', 'DynamicLexBFS.PaperLinearRequest.request_count', 'DynamicLexBFS.PaperRowCounter.count_correct', 'DynamicLexBFS.PaperLinearHistory.initialized_controls_independent', 'DynamicLexBFS.PaperAffineQuery.row_mean', 'DynamicLexBFS.PaperLinearHistory.loop_mean', 'DynamicLexBFS.PaperLinearDictionary.step_correct', 'DynamicLexBFS.PaperLinearDictionary.step_mean', 'DynamicLexBFS.PaperRowLookup.rows_lookup'}
            if evidence['card'] in ['wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['bounded_tagged_child_key_range_and_injectivity_verified','actual_child_read_write_dictionary_refinement_verified',
                             'actual_empty_owner_initialization_dictionary_refinement_verified','child_dictionary_request_allowances_verified',
                             'numeric_request_margin_derives_segment_safety_verified','actual_initialized_prior_state_same_seed_segment_verified',
                             'child_client_full_word_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperWordKeys.pack_bound','DynamicLexBFS.PaperChildWordProgram.read_correct',
                    'DynamicLexBFS.PaperChildWordProgram.request_allowances','DynamicLexBFS.PaperChildWordProgram.put_correct',
                    'DynamicLexBFS.PaperChildWordProgram.initialize_correct','DynamicLexBFS.PaperChildWordModel.empty_owner',
                    'DynamicLexBFS.PaperDictionarySegment.safe_margin','DynamicLexBFS.PaperDictionarySegment.initialized_segment',
                    'DynamicLexBFS.PaperChildWordCost.clients_mean','DynamicLexBFS.PaperChildWordCost.initialize_mean'}
            if evidence['card'] in ['requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['reply_driven_concrete_client_refinement_and_termination_verified',
                             'actual_reply_branch_and_cursor_seed_independence_verified',
                             'reply_driven_retained_seed_full_word_mean_verified',
                             'actual_initialized_prefix_reply_driven_segment_verified',
                             'exact_source_deferred_position_words_and_requests_verified',
                             'concrete_position_edit_refinement_and_other_field_frames_verified',
                             'actual_graph_position_stage_suffix_expected_bound_verified',
                             'accepted_cache_reuse_import_closed_and_hash_bound']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperRequestCorrect.loop_correct','DynamicLexBFS.PaperRequestMean.loop_mean',
                    'DynamicLexBFS.PaperRequestMean.initialized_segment','DynamicLexBFS.PaperPositionWordProgram.finish_meaning',
                    'DynamicLexBFS.PaperPositionWordProgram.other_field_frame','DynamicLexBFS.PaperPositionWordGraph.actual_update_position'}
            if evidence['card'] in ['indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['request_bind_exact_semantics_and_meters_verified',
                             'canonical_self_or_sentinel_pointer_default_representation_verified',
                             'empty_initialization_and_edit_numeric_pointer_closure_verified',
                             'indexed_pointer_read_write_refinement_and_frames_verified',
                             'actual_four_indexed_edits_and_exact_source_meters_verified',
                             'concrete_sum_address_codec_and_source_transport_verified',
                             'actual_indexed_edits_retained_seed_full_word_means_verified',
                             'all_indexed_temporary_and_key_word_ranges_derived_locally']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperRequestBind.meaning_bind','DynamicLexBFS.PaperIndexedWordModel.put_rep',
                    'DynamicLexBFS.PaperIndexedWordModel.put_frame','DynamicLexBFS.PaperIndexedWordModel.word_domain',
                    'DynamicLexBFS.PaperIndexedWordCost.program_correct','DynamicLexBFS.PaperIndexedWordCost.correct_mean',
                    'DynamicLexBFS.PaperIndexedWordTransport.encode_bound','DynamicLexBFS.PaperIndexedWordCost.member_correct_mean'}
            if evidence['card'] in ['memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['indexed_edits_semantic_disjoint_region_frames_verified',
                             'same_dictionary_member_links_and_owner_refinement_verified',
                             'actual_owner_dependent_branches_and_exact_source_meters_verified',
                             'member_edit_numeric_closure_and_word_domains_derived',
                             'actual_empty_test_semantics_and_complete_word_mean_verified',
                             'actual_transfer_and_seeding_source_equivalence_verified',
                             'finite_member_loops_correct_terminated_and_source_meter_exact',
                             'complete_member_edit_and_linear_batch_retained_seed_means_verified',
                             'outer_heap_fields_preserved_through_member_programs']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperIndexedWordFrame.program_keeps','DynamicLexBFS.PaperMemberWordModel.owner_write_rep',
                    'DynamicLexBFS.PaperMemberWordLinks.links_correct','DynamicLexBFS.PaperMemberWordCorrect.program_correct',
                    'DynamicLexBFS.PaperMemberWordLoops.transfer_source','DynamicLexBFS.PaperMemberWordLoops.seeding_source',
                    'DynamicLexBFS.PaperMemberWordLoops.batch_correct','DynamicLexBFS.PaperMemberWordCost.batch_correct_mean',
                    'DynamicLexBFS.PaperMemberWordEmpty.meaning_correct','DynamicLexBFS.PaperMemberWordCost.edit_correct_mean',
                    'DynamicLexBFS.PaperMemberWordCost.empty_correct_mean'}
            if evidence['card'] in ['outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['joint_member_outer_empty_model_and_word_domains_derived',
                             'outer_edits_preserve_actual_member_fields_verified',
                             'same_dictionary_actual_split_append_source_states_meters_verified',
                             'actual_returned_empty_test_controls_outer_splice_verified',
                             'complete_split_append_retained_seed_linear_word_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperOuterWordModel.members_frame','DynamicLexBFS.PaperOuterWordProgram.batch_correct',
                    'DynamicLexBFS.PaperOuterWordProgram.split_correct','DynamicLexBFS.PaperOuterWordProgram.append_correct',
                    'DynamicLexBFS.PaperOuterWordCost.split_correct_mean','DynamicLexBFS.PaperOuterWordCost.append_correct_mean'}
            if evidence['card'] in ['frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['initialized_cell_pointer_range_and_actual_edit_preservation_verified', 'actual_front_read_and_returned_code_bounds_derived', 'same_dictionary_peek_pop_focus_exact_source_answers_states_meters_verified', 'full_front_output_numeric_closure_and_cell_range_preserved', 'complete_front_clients_retained_seed_constant_word_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperFrontWordCost.pop_correct_mean', 'DynamicLexBFS.PaperCellWordRange.append_cells', 'DynamicLexBFS.PaperFrontWordRead.peek_meaning', 'DynamicLexBFS.PaperCellWordRange.source_cells', 'DynamicLexBFS.PaperFrontWordCost.focus_correct_mean', 'DynamicLexBFS.PaperFrontWordFocus.program_correct', 'DynamicLexBFS.PaperFrontWordPop.program_correct', 'DynamicLexBFS.PaperFrontWordCost.peek_correct_mean', 'DynamicLexBFS.PaperFrontWordRead.peek_codes', 'DynamicLexBFS.PaperCellWordRange.split_cells'}
            if evidence['card'] in ['frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                expected.add('DynamicLexBFS.PaperCellWordRange.empty_cells')
            if evidence['card'] in ['certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['fixed_certificate_record_encoding_decode_and_field_word_bounds_verified', 'actual_seven_request_record_read_write_refinement_and_frames_verified', 'actual_fork_replace_certificate_pop_counter_source_meter_refinement_verified', 'certificate_cell_map_actual_read_write_hit_pop_refinement_verified', 'node_cell_map_and_partition_disjoint_frames_verified', 'complete_certificate_and_cell_map_retained_seed_word_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperCertificateWord.pop_correct', 'DynamicLexBFS.PaperCellMapWord.write_mean', 'DynamicLexBFS.PaperCertificateWord.write_correct', 'DynamicLexBFS.PaperCellMapWord.hit_frames', 'DynamicLexBFS.PaperCertificateWord.frame_partition', 'DynamicLexBFS.PaperCertificateWord.decode_columns', 'DynamicLexBFS.PaperCellMapWord.pop_frames', 'DynamicLexBFS.PaperCellMapWord.pop_correct', 'DynamicLexBFS.PaperCellMapWord.read_mean', 'DynamicLexBFS.PaperCertificateWord.fork_correct_mean', 'DynamicLexBFS.PaperCertificateWord.replace_correct_mean', 'DynamicLexBFS.PaperCellMapWord.hit_correct', 'DynamicLexBFS.PaperCertificateWord.read_meaning', 'DynamicLexBFS.PaperCellMapWord.pop_mean', 'DynamicLexBFS.PaperCertificateWord.pop_correct_mean', 'DynamicLexBFS.PaperCertificateWord.replace_correct', 'DynamicLexBFS.PaperCellMapWord.node_frame', 'DynamicLexBFS.PaperCellMapWord.hit_mean', 'DynamicLexBFS.PaperCertificateWord.fork_correct'}
            if evidence['card'] in ['machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_member_split_pop_semantic_tag7_frames_verified', 'actual_map_target_bound_and_same_dictionary_machine_model_derived', 'actual_machine_pop_split_source_states_registers_and_complete_meters_verified', 'actual_grouped_machine_loop_correct_terminated_and_volume_derived', 'actual_machine_counter_and_slot_growth_derived', 'complete_retained_seed_machine_step_and_group_loop_word_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperMachineFrame.member_frame', 'DynamicLexBFS.PaperMachineWord.pop_bounds', 'DynamicLexBFS.PaperMachineFrame.split_frame', 'DynamicLexBFS.PaperMachineWordLoop.loop_correct_mean', 'DynamicLexBFS.PaperMachineWord.target_bound', 'DynamicLexBFS.PaperMachineWordLoop.loop_correct', 'DynamicLexBFS.PaperMachineWordLoop.split_correct_mean', 'DynamicLexBFS.PaperMachineWord.split_bounds', 'DynamicLexBFS.PaperMachineWord.split_correct', 'DynamicLexBFS.PaperMachineWordLoop.pop_correct_mean', 'DynamicLexBFS.PaperMachineWordLoop.loop_counters', 'DynamicLexBFS.PaperMachineFrame.pop_frame', 'DynamicLexBFS.PaperMachineWord.pop_correct'}
            if evidence['card'] in ['groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_bounded_local_scratch_chains_and_walks_verified', 'actual_touched_head_reset_and_record_release_accounted', 'actual_grouping_derived_from_collected_pairs_and_machine_frames_verified', 'same_source_refinement_and_advance_composed_with_derived_invariants', 'complete_retained_seed_grouping_refinement_advance_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperRefineWord.advance_mean', 'DynamicLexBFS.PaperGroupingWordProgram.accumulate_correct', 'DynamicLexBFS.PaperRefineWord.advance_correct', 'DynamicLexBFS.PaperGroupingWordModel.reset_rep', 'DynamicLexBFS.PaperGroupingWordProgram.emit_correct', 'DynamicLexBFS.PaperGroupingCollect.grouped_bounds', 'DynamicLexBFS.PaperGroupingCollect.collected_bounds', 'DynamicLexBFS.PaperRefineWord.pop_counters', 'DynamicLexBFS.PaperGroupingWord.group_mean', 'DynamicLexBFS.PaperRefineWord.refine_mean', 'DynamicLexBFS.PaperGroupingWordModel.machine_frame', 'DynamicLexBFS.PaperRefineWord.refine_correct', 'DynamicLexBFS.PaperGroupingWord.group_correct', 'DynamicLexBFS.PaperGroupingArena.walk_correct', 'DynamicLexBFS.PaperGroupingArena.pushed_closed', 'DynamicLexBFS.PaperGroupingCollect.collect_correct'}
            if evidence['card'] in ['groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['explicit_public_source_equation_composition_verified']
                expected|={'DynamicLexBFS.PaperGroupingSource.'+n for n in ['collect_cons','refine_value','advance_value']}
            if evidence['card'] in ['recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['static_recording_observable_base_projection_equivalence_verified', 'actual_readonly_word_RAM_adjacency_walks_counted', 'actual_root_isolating_word_initialization_and_seeding_verified', 'actual_named_focus_advance_projection_and_growth_verified', 'actual_finite_named_replay_projection_invariants_termination_and_costs_verified', 'actual_initialized_search_complete_retained_seed_word_mean_verified']:
                    assert evidence[flag],flag
                assert evidence['full_static_recording_extraction_and_verifier_word_mean_verified']==(evidence['card'] in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert not evidence['dynamic_visited_representation_verified']
                assert not evidence['readonly_graph_input_construction_and_global_storage_verified']
                expected|={'DynamicLexBFS.PaperRecordingWordStep.advance_counters', 'DynamicLexBFS.PaperRecordingWordReplay.replay_mean', 'DynamicLexBFS.PaperRecordingWordSource.extract_base', 'DynamicLexBFS.PaperRecordingWordHeader.program_correct', 'DynamicLexBFS.PaperRecordingWordSeed.create_correct', 'DynamicLexBFS.PaperRecordingWordSeed.create_counters', 'DynamicLexBFS.PaperRecordingWordFrame.append_frame', 'DynamicLexBFS.PaperRecordingWordFrame.focus_bound', 'DynamicLexBFS.PaperRecordingWordStep.advance_correct', 'DynamicLexBFS.PaperRecordingWordSearch.search_correct', 'DynamicLexBFS.PaperRecordingWordSearch.search_mean', 'DynamicLexBFS.PaperRecordingWordSeed.seed_correct', 'DynamicLexBFS.PaperRecordingWordGraph.read_meaning', 'DynamicLexBFS.PaperRecordingWordSource.replay_base', 'DynamicLexBFS.PaperRecordingWordReplay.replay_correct'}
            if evidence['card'] in ['extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_stored_cell_encoding_from_source_shape_derived','actual_member_and_node_extraction_source_results_and_complete_meters_verified','actual_valid_extraction_correct_linear_cost_and_retained_seed_mean_verified']:
                    assert evidence[flag],flag
                assert evidence['new_extraction_word_declarations']==10
                expected|={'DynamicLexBFS.PaperExtractionWordDomain.stored_model_cells', 'DynamicLexBFS.PaperExtractionWordCorrect.extract_mean', 'DynamicLexBFS.PaperExtractionWordRead.read_meaning', 'DynamicLexBFS.PaperExtractionWordCorrect.extract_correct', 'DynamicLexBFS.PaperExtractionWordMembers.walk_meaning'}
            if evidence['card'] in ['recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_graph_measurement_and_row_counting_full_cost_derived','actual_recorder_source_invariant_root_and_fuel_from_paper_inputs_derived','actual_canonical_recording_word_program_composed','complete_retained_seed_canonical_recording_word_mean_verified']:
                    assert evidence[flag],flag
                assert evidence['new_record_join_declarations']==10
                expected|={'DynamicLexBFS.PaperRecordWordSearch.search_paper', 'DynamicLexBFS.PaperRecordWordMeasure.measure_source', 'DynamicLexBFS.PaperRecordWordDomain.source_model', 'DynamicLexBFS.PaperRecordWordMean.record_mean', 'DynamicLexBFS.PaperRecordWordProgram.record_correct', 'DynamicLexBFS.PaperRecordWordDomain.paper_bounds', 'DynamicLexBFS.PaperRecordWordMeasure.measure_meaning'}
            if evidence['card'] in ['recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                expected.add('DynamicLexBFS.PaperRecordWordDomain.measurement_domain')
            if evidence['card'] in ['verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_scratch_key_reset_derived_without_zero_map_premise','actual_bounded_count_build_consume_source_and_complete_meters_verified','actual_multiset_and_tree_compare_correct_complete_word_means_verified']:
                    assert evidence[flag],flag
                assert evidence['new_verifier_word_declarations']==18
                assert evidence['candidate_identity_leaf_rest_null_residue_word_composition_verified']==(evidence['card'] in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert evidence['canonical_record_compare_word_pipeline_composed']==(evidence['card'] in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                expected|={'DynamicLexBFS.PaperVerifierWordBag.check_correct', 'DynamicLexBFS.PaperVerifierWordReset.reset_correct', 'DynamicLexBFS.PaperVerifierWordCompare.compare_mean', 'DynamicLexBFS.PaperVerifierWordReset.both_correct', 'DynamicLexBFS.PaperVerifierWordCompare.compare_correct', 'DynamicLexBFS.PaperVerifierWordConsume.consume_correct', 'DynamicLexBFS.PaperVerifierWordTable.write_lookup', 'DynamicLexBFS.PaperVerifierWordBag.check_mean', 'DynamicLexBFS.PaperVerifierWordBuild.source_bounds', 'DynamicLexBFS.PaperVerifierWordCompare.compare_meaning', 'DynamicLexBFS.PaperVerifierWordBuild.build_correct', 'DynamicLexBFS.PaperVerifierWordCompare.ordered_requests'}
            if evidence['card'] in ['verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['explicit_verifier_source_transition_and_result_transport_verified']
                assert evidence['new_verifier_word_join_declarations']==32 and evidence['new_public_verifier_source_equations']==14
                review_path=ROOT/evidence['verifier_six_attempt_review_path']
                assert hashlib.sha256(review_path.read_bytes()).hexdigest()==evidence['verifier_six_attempt_review_sha256']
                review=json.loads(review_path.read_bytes());assert review['submissions']==6 and not review['exit_achieved'] and review['maximum_join_submissions']==3
                expected.add('DynamicLexBFS.PaperVerifierWordSource.consume_positive')
            if evidence['card'] in ['verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                for flag in ['actual_verifier_program_write_scopes_and_map_namespace_frames_derived','actual_integer_handle_map_checker_source_complete_cost_and_mean_verified','actual_candidate_identity_source_complete_cost_and_mean_verified']:
                    assert evidence[flag],flag
                assert evidence['new_verifier_maps_declarations']==43
                assert evidence['nullable_rest_value_encoding_and_validation_instantiated']==(evidence['card'] in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                assert evidence['expected_candidate_map_population_word_composition_verified']==(evidence['card'] in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                expected|={'DynamicLexBFS.PaperVerifierMapInit.sweep_correct', 'DynamicLexBFS.PaperVerifierIdentityWord.list_characterization', 'DynamicLexBFS.PaperVerifierIdentityScan.scan_correct', 'DynamicLexBFS.PaperVerifierMapCheck.check_correct', 'DynamicLexBFS.PaperVerifierMapBasic.install_correct', 'DynamicLexBFS.PaperVerifierIdentityWord.check_mean', 'DynamicLexBFS.PaperVerifierCountFrames.bag_other_row', 'DynamicLexBFS.PaperVerifierIdentityWord.check_correct', 'DynamicLexBFS.PaperVerifierMapCheck.check_mean', 'DynamicLexBFS.PaperVerifierWriteScope.meaning_frame', 'DynamicLexBFS.PaperVerifierCountFrames.bag_writes', 'DynamicLexBFS.PaperVerifierMapAgrees.agrees_correct'}
            if evidence['card'] in ['verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_verifier_cache_declarations']==38
                assert evidence['nullable_rest_value_encoding_and_validation_instantiated']
                assert evidence['expected_candidate_map_population_word_composition_verified']
                assert evidence['candidate_identity_leaf_rest_null_residue_word_composition_verified']
                assert evidence['canonical_record_compare_word_pipeline_composed']==(evidence['card'] in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                expected|={'DynamicLexBFS.PaperVerifierRestWord.check_mean', 'DynamicLexBFS.PaperVerifierRestWord.check_correct', 'DynamicLexBFS.PaperVerifierCacheWord.check_mean', 'DynamicLexBFS.PaperVerifierCacheWord.check_correct', 'DynamicLexBFS.PaperVerifierMapFrames.check_frame', 'DynamicLexBFS.PaperVerifierPopulateInit.build_correct', 'DynamicLexBFS.PaperVerifierNullable.check_transport', 'DynamicLexBFS.PaperVerifierPopulateWord.populate_correct', 'DynamicLexBFS.PaperVerifierPopulateInit.build_mean'}
            if evidence['card'] in ['verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_verifier_full_declarations']==21
                for flag in ['canonical_output_word_fields_derived_from_replay_equivalence','standard_input_word_margin_implies_dictionary_record_room','concrete_fresh_dictionary_instantiated','canonical_record_compare_word_pipeline_composed','full_static_recording_extraction_and_verifier_word_mean_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperVerifierRecordedDomain.room_from_margin', 'DynamicLexBFS.PaperVerifierRecordedDomain.population_fits', 'DynamicLexBFS.PaperVerifierRecordedMean.check_mean', 'DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_recoveries', 'DynamicLexBFS.PaperVerifierRecordedMean.fresh_model', 'DynamicLexBFS.PaperVerifierRecordedMean.promised_mean', 'DynamicLexBFS.PaperVerifierRecordedWord.check_correct', 'DynamicLexBFS.PaperVerifierReplayFields.canonical_fits', 'DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_acceptance'}
            if evidence['card']=='partitionoutput':
                assert evidence['new_partition_output_declarations']==12
                assert evidence['explicit_partition_materialization_quadratic_witness_verified']
                assert current_closures[0]['theorem']=='DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_acceptance'
                expected|={'DynamicLexBFS.PaperPartitionMass.equiv_mass', 'DynamicLexBFS.PaperPartitionOutput.total_mass', 'DynamicLexBFS.PaperPartitionOutput.actual_witness', 'DynamicLexBFS.PaperPartitionOutput.prefix_mass'}
            if evidence['card'] in ['cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_cache_walk_declarations']==11
                for flag in ['actual_cached_parent_and_right_walk_word_programs_verified','actual_cached_walk_complete_retained_seed_means_verified','actual_cached_update_source_read_bound_instantiated_in_word_walk_counts','explicit_partition_materialization_quadratic_witness_verified']:
                    assert evidence[flag],flag
                assert evidence['dynamic_cache_normalization_word_verified']==(evidence['card'] in ['cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'])
                for flag in ['new_heap_word_model_instantiated_by_active_program','dynamic_active_word_update_composed']:
                    assert not evidence[flag],flag
                expected|={'DynamicLexBFS.PaperCacheWordWalk.up_meaning', 'DynamicLexBFS.PaperCacheWordSuffix.update_walks', 'DynamicLexBFS.PaperCacheWordWalk.down_meaning', 'DynamicLexBFS.PaperPartitionOutput.prefix_mass', 'DynamicLexBFS.PaperCacheWordMean.up_mean', 'DynamicLexBFS.PaperCacheWordMean.down_mean', 'DynamicLexBFS.PaperPartitionOutput.total_mass', 'DynamicLexBFS.PaperPartitionOutput.actual_witness', 'DynamicLexBFS.PaperPartitionMass.equiv_mass'}
            if evidence['card'] in ['cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_cache_normalization_declarations']==9
                for flag in ['dynamic_cache_normalization_word_verified','dynamic_normalization_graph_cache_correctness_instantiated','dynamic_normalization_complete_retained_seed_mean_verified','dynamic_normalization_unrelated_key_and_source_store_frames_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperCacheNormSource.normalize_frames', 'DynamicLexBFS.PaperCacheNormWord.correct', 'DynamicLexBFS.PaperCacheNormMean.mean', 'DynamicLexBFS.PaperCacheNormMean.cache_and_mean'}
            if evidence['card'] in ['rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_indexed_row_declarations']==26
                for flag in ['dynamic_indexed_row_append_erase_word_verified','dynamic_both_row_transfer_orders_word_verified','native_pointer_word_domains_and_address_safety_verified','actual_graph_row_edits_correctness_and_full_expected_cost_instantiated','indexed_row_expected_cost_is_about_same_actual_program']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperRowWordProgram.transfer_correct', 'DynamicLexBFS.PaperRowWordProgram.correct', 'DynamicLexBFS.PaperRowWordMean.graph_edit_mean', 'DynamicLexBFS.PaperRowWordMean.edit_mean', 'DynamicLexBFS.PaperRowWordModel.count_le_next', 'DynamicLexBFS.PaperRowWordMean.transfer_mean', 'DynamicLexBFS.PaperRowPointerDomain.code_safe'}
            if evidence['card'] in ['rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_stored_row_read_declarations']==16
                for flag in ['native_stored_row_traversal_word_verified','indexed_row_queries_word_verified','edit_then_neighbor_read_same_state_word_mean_verified','native_row_read_addresses_values_and_counter_domains_verified','updated_neighbor_relation_and_nodup_instantiated']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperRowReadNative.fuel_word', 'DynamicLexBFS.PaperRowQueryWord.mean', 'DynamicLexBFS.PaperRowReadNative.row_domains', 'DynamicLexBFS.PaperRowReadJoin.mean', 'DynamicLexBFS.PaperRowReadJoin.correct', 'DynamicLexBFS.PaperRowQueryWord.correct', 'DynamicLexBFS.PaperRowReadWord.mean', 'DynamicLexBFS.PaperRowReadWord.correct', 'DynamicLexBFS.PaperRowReadJoin.edited_neighbors_mean', 'DynamicLexBFS.PaperRowReadNative.row_correct'}
            if evidence['card'] in ['treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_dynamic_scalar_scan_declarations']==23
                for flag in ['dynamic_scalar_fields_word_verified','node_metadata_scalar_projection_instantiated','actual_flag_loop_word_means_verified','actual_prefix_scan_word_mean_verified','stored_neighbor_and_prefix_scan_same_state_composed']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperDynamicScalar.write_correct', 'DynamicLexBFS.PaperScalarMaintenance.marks_mean', 'DynamicLexBFS.PaperScalarMaintenance.marked_frame', 'DynamicLexBFS.PaperPrefixScanWord.query_word_domains', 'DynamicLexBFS.PaperScalarMaintenance.node_correct', 'DynamicLexBFS.PaperScalarMaintenance.marks_correct', 'DynamicLexBFS.PaperScalarMaintenance.node_mean', 'DynamicLexBFS.PaperDynamicScalar.read_mean', 'DynamicLexBFS.PaperDynamicScalar.write_frame', 'DynamicLexBFS.PaperScalarMaintenance.node_project', 'DynamicLexBFS.PaperPrefixScanWord.scan_correct', 'DynamicLexBFS.PaperPrefixScanWord.scan_mean', 'DynamicLexBFS.PaperNeighborScanWord.mean', 'DynamicLexBFS.PaperDynamicScalar.write_mean', 'DynamicLexBFS.PaperNeighborScanWord.correct'}
            if evidence['card'] in ['treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_full_tree_state_declarations']==9
                for flag in ['absent_child_owner_identity_derived','full_tree_node_state_join_verified','full_tree_edge_state_join_verified','full_tree_source_models_preserved','full_tree_node_edge_retained_seed_means_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperTreeWordSource.node_valid', 'DynamicLexBFS.PaperTreeWordSource.edge_valid', 'DynamicLexBFS.PaperTreeWordSource.node_fields', 'DynamicLexBFS.PaperTreeWordSource.edge_project', 'DynamicLexBFS.PaperTreeEdgeWord.correct_mean', 'DynamicLexBFS.PaperTreeWordSource.absent_init', 'DynamicLexBFS.PaperTreeNodeWord.correct_mean', 'DynamicLexBFS.PaperTreeWordState.client_growth', 'DynamicLexBFS.PaperTreeWordSource.edge_shape'}
            if evidence['card'] in ['treeprepare','treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_tree_prepare_declarations']==20
                for flag in ['actual_tree_queries_and_level_means_verified','full_prepare_state_and_cost_join_verified','source_prepared_tree_invariant_derived','actual_tree_record_growth_instantiated','prepare_frontier_and_root_increment_domains_derived']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperTreeReadWord.parent_correct_mean', 'DynamicLexBFS.PaperTreePrepareWord.correct_mean', 'DynamicLexBFS.PaperTreePrepareSource.root_level_room', 'DynamicLexBFS.PaperTreeCallGrowth.run_growth', 'DynamicLexBFS.PaperTreeCallGrowth.edge_growth', 'DynamicLexBFS.PaperTreePrepareSource.shape', 'DynamicLexBFS.PaperTreePrepareSource.valid', 'DynamicLexBFS.PaperTreeReadWord.level_meaning', 'DynamicLexBFS.PaperTreeCallGrowth.node_growth', 'DynamicLexBFS.PaperTreePrepareSource.frontier', 'DynamicLexBFS.PaperTreeReadWord.level_correct_mean', 'DynamicLexBFS.PaperTreeReadWord.inspect_correct_mean'}
            if evidence['card'] in ['treecontrol','firsthitrow','firsthitjoin']:
                assert evidence['new_tree_controller_declarations']==15
                for flag in ['full_reparent_assign_cleanup_state_cost_joins_verified','original_first_hit_and_cleanup_fields_verified','intermediate_preconditions_and_leaf_safety_derived','controller_actual_growth_and_frontier_bounds_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperTreeControllerSource.reparent_shape', 'DynamicLexBFS.PaperTreeControllerWord.assign_correct_mean', 'DynamicLexBFS.PaperTreeControllerSource.assign_frontier', 'DynamicLexBFS.PaperTreeControllerSource.prepared_leaf', 'DynamicLexBFS.PaperTreeControllerSource.cleanup_valid', 'DynamicLexBFS.PaperTreeControllerSource.edge_levels', 'DynamicLexBFS.PaperTreeControllerWord.cleanup_correct_mean', 'DynamicLexBFS.PaperTreeControllerSource.reparent_valid', 'DynamicLexBFS.PaperTreeControllerSource.reparent_frontier', 'DynamicLexBFS.PaperTreeReparentWord.correct_mean', 'DynamicLexBFS.PaperTreeControllerSource.growth_add', 'DynamicLexBFS.PaperTreeControllerSource.cleanup_shape', 'DynamicLexBFS.PaperTreeControllerSource.assign_valid', 'DynamicLexBFS.PaperTreeControllerSource.assign_shape', 'DynamicLexBFS.PaperTreeControllerSource.cleanup_frontier'}
            if evidence['card'] in ['firsthitrow','firsthitjoin']:
                assert evidence['new_first_hit_row_declarations']==17
                for flag in ['actual_lazy_guard_and_settled_means_verified','full_first_hit_step_and_row_state_cost_joins_verified','source_pivot_invariants_and_intermediate_domains_derived','first_hit_actual_growth_and_degree_mean_verified']:
                    assert evidence[flag],flag
                expected|={'DynamicLexBFS.PaperFirstHitRowSource.shape', 'DynamicLexBFS.PaperFirstHitFlagsWord.flag_true', 'DynamicLexBFS.PaperFirstHitStepWord.correct_mean', 'DynamicLexBFS.PaperFirstHitFlagsWord.mark_correct_mean', 'DynamicLexBFS.PaperFirstHitWordState.position_words', 'DynamicLexBFS.PaperFirstHitWordState.queries_correct_mean', 'DynamicLexBFS.PaperFirstHitFlagsWord.guard_meaning', 'DynamicLexBFS.PaperFirstHitFlagsWord.flag_project', 'DynamicLexBFS.PaperFirstHitRowSource.root_seen', 'DynamicLexBFS.PaperFirstHitRowSource.correct', 'DynamicLexBFS.PaperFirstHitRowSource.row_correct', 'DynamicLexBFS.PaperFirstHitSettledWord.inspect_correct_mean', 'DynamicLexBFS.PaperFirstHitSettledWord.settled_correct_mean', 'DynamicLexBFS.PaperFirstHitRowSource.row_cons', 'DynamicLexBFS.PaperFirstHitRowSource.frontier', 'DynamicLexBFS.PaperFirstHitRowWord.correct_mean', 'DynamicLexBFS.PaperFirstHitFlagsWord.guard_correct_mean'}
            if evidence['card']=='firsthitjoin':
                assert evidence['new_first_hit_join_declarations']==18
                assert evidence['typed_position_query_reply_state_mean_join_verified'] and evidence['original_failed_card_targets_preserved']
                expected|={'DynamicLexBFS.PaperFirstHitPositionJoin.correct_mean'}
            assert {c['theorem'] for c in subclauses}==expected
            assert progress['checked_paper_subclauses']==subclauses
            for clause in subclauses:
                assert clause['claim_id'] in ((['LEX:extra:cache'] if evidence['card'] in ['cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else [])+
                    (['LEX:prop:verify','LEX:thm:complexity','LEX:extra:reclamation','LEX:lem:fringe','LEX:lem:correction','LEX:extra:child_index','LEX:lem:aux','LEX:extra:registration','LEX:lem:noop','LEX:extra:mixed_sequences','LEX:complexity:probability']
                    if evidence['card'] in ['suffixclients','storedcomposition','activegraph','allentry','hashmean','linearresize','dictionary','wordclients','requestcomposition','indexedword','memberword','outerword','frontword','certificateword','machineword','groupingword','groupingjoin','recordingword','extractionword','recordjoin','verifierword','verifierjoin','verifiermaps','verifiercache','verifierfull','partitionoutput','cachewalk','cachenorm','rowwords','rowread','treeclients','treestate','treeprepare','treecontrol','firsthitrow','firsthitjoin'] else ['LEX:prop:verify']))
                assert clause['theorem'] in raw_result['theorem_names']
                assert set(raw_result['axioms'][clause['theorem']])<={'propext','Classical.choice','Quot.sound'}
        assert progress['closes_full_paper_claim']==bool(current_closures)
        assert progress.get('closed_claim_ids',[])==[c['id'] for c in current_closures]
        registry_path=ROOT/'bfs/formal/paper/claim_closures.json'
        closures=json.loads(registry_path.read_bytes())['claims'] if registry_path.exists() else current_closures
        assert all(c in closures for c in current_closures)
        assert len(closures)==len({c['id'] for c in closures})
        for closure in closures:
            # This is an explicitly reconciled mathematical result, not a
            # blanket promotion of the selected-charge or runtime theorems.
            rules={
                'LEX:extra:cache':('PaperCachedRepair','DynamicLexBFS.PaperCachedRepair.update_cache_bound'),
                'LEX:thm:correct':('PaperGrowingSequence','DynamicLexBFS.PaperGrowingSequence.initialized_correct'),
                'LEX:extra:mixed_sequences':('PaperGrowingSequence','DynamicLexBFS.PaperGrowingSequence.initialized_run'),
                'LEX:prop:proj':('PaperProjection','DynamicLexBFS.PaperProjection.projection_correct_words'),
                'LEX:lem:undirected':('PaperProjection','DynamicLexBFS.PaperProjection.component_concatenation'),
                'LEX:lem:correction':('PaperStoredComposition','DynamicLexBFS.PaperStoredComposition.boundary_correct_client_bound'),
                'LEX:prop:verify':('PaperVerifierRecordedAcceptance','DynamicLexBFS.PaperVerifierRecordedAcceptance.fresh_acceptance'),
                **{'LEX:complexity:'+part:('PaperTimeClausesMean','DynamicLexBFS.PaperTimeClausesMean.initialized_correct_mean')
                   for part in ['active','inert','blocks','global','probability']}}
            assert closure['id'] in rules
            module,theorem=rules[closure['id']]
            assert closure['theorem']==theorem
            if module=='PaperTimeClausesMean':
                from math_round import verify_accepted_record
                reference=closure['accepted_evidence'];accepted_path=ROOT/reference['path']
                assert hashlib.sha256(accepted_path.read_bytes()).hexdigest()==reference['sha256']
                time_checked=verify_accepted_record(accepted_path)
                assert time_checked['lexbfs_paper_time_clauses_proved'] and time_checked['full_expected_runtime_proved']
                mapping=closure['model_mapping']
                assert hashlib.sha256((ROOT/mapping['path']).read_bytes()).hexdigest()==mapping['sha256']
            closure_result_path=ROOT/closure['kernel_result']
            assert hashlib.sha256(closure_result_path.read_bytes()).hexdigest()==closure['kernel_result_sha256']
            raw_result=json.loads(closure_result_path.read_bytes())
            assert raw_result['status']=='passed_source_bound_types_axioms_imported_kernel'
            assert raw_result['kernel']['fresh'] and raw_result['kernel']['includes_imports'] and raw_result['kernel']['status']=='passed'
            assert closure['theorem'] in raw_result['theorem_names']
            assert closure['theorem'] in raw_result['axioms']
            assert set(raw_result['axioms'][closure['theorem']])<={'propext','Classical.choice','Quot.sound'}
            for support in closure.get('supporting_theorems',[]):
                assert support in raw_result['theorem_names'] and set(raw_result['axioms'][support])<={'propext','Classical.choice','Quot.sound'}
            assert hashlib.sha256((ROOT/closure['source']).read_bytes()).hexdigest()==closure['source_sha256']==raw_result['source_sha256'][module]
            assert hashlib.sha256((ROOT/closure['type_log']).read_bytes()).hexdigest()==closure['type_log_sha256']==raw_result['type_log_sha256']
            frozen=json.loads(closure_result_path.with_name('sources.json').read_bytes())
            assert {m:e['sha256'] for m,e in frozen['sources'].items()}==raw_result['source_sha256']
            for entry in frozen['sources'].values():
                assert hashlib.sha256((ROOT/'bfs/formal/paper'/entry['path']).read_bytes()).hexdigest()==entry['sha256']
        assert set(progress['claim_ids'])<=ids and set(progress['obligation_ids'])<=task_ids
        for task in tasks:
            if task['id'] in progress['obligation_ids']:
                task.update(status='in_progress_component_checked_full_exit_open',component_evidence=progress)
        for r in rounds:
            if any(t['id'] in progress['obligation_ids'] for t in r['obligations']):
                r['status']='in_progress_component_checked_full_exit_open'
        for claim in claims:
            if claim['id'] in progress['claim_ids']:
                claim['current_mathematical_component']=progress
    for claim in claims:
        matched=[c for c in closures if c['id']==claim['id']]
        claim['mathematical_claim_complete']=bool(matched)
        if matched:
            assert claim['required_for_paper_formalization']
            claim['paper_scope_status']='proved_by_current_mathematical_development'
            claim['mathematical_closure_evidence']=matched
    # Corrections are distinct from proofs: retain the literal old rows and
    # independently validate the refutation that motivates a corrected target.
    corrections_path=ROOT/'bfs/formal/paper/claim_corrections.json'
    corrections=json.loads(corrections_path.read_bytes())['claims'] if corrections_path.exists() else []
    assert len(corrections)==len({c['id'] for c in corrections})
    for correction in corrections:
        claim=next(c for c in claims if c['id']==correction['id'])
        assert claim['id']=='LEX:extra:component_updates' and not claim['mathematical_claim_complete']
        assert correction['original_claim']==claim['claim']
        raw_path=ROOT/correction['kernel_result']
        assert hashlib.sha256(raw_path.read_bytes()).hexdigest()==correction['kernel_result_sha256']
        raw=json.loads(raw_path.read_bytes())
        assert raw['status']=='passed_source_bound_types_axioms_imported_kernel'
        assert raw['kernel']['fresh'] and raw['kernel']['includes_imports'] and raw['kernel']['status']=='passed'
        for theorem in [correction['refutation_theorem'],*correction['supporting_theorems']]:
            assert theorem in raw['theorem_names'] and set(raw['axioms'][theorem])<={'propext','Classical.choice','Quot.sound'}
        frozen=json.loads(raw_path.with_name('sources.json').read_bytes())
        assert {m:e['sha256'] for m,e in frozen['sources'].items()}==raw['source_sha256']
        for entry in frozen['sources'].values():
            assert hashlib.sha256((ROOT/'bfs/formal/paper'/entry['path']).read_bytes()).hexdigest()==entry['sha256']
        manuscript_path=ROOT/correction['manuscript_change_receipt']
        assert hashlib.sha256(manuscript_path.read_bytes()).hexdigest()==correction['manuscript_change_receipt_sha256']
        claim['current_statement_correction']=correction
        claim['paper_scope_status']='original_component_rebuild_budget_refuted_corrected_accounting_open'
    clarifications=config.get('claim_domain_clarifications',{})
    for claim in claims:
        if claim['id'] in clarifications:
            claim['current_domain_clarification']=clarifications[claim['id']]
    boundary_config=config['completion_boundary']
    boundary_path=ROOT/boundary_config['path']
    boundary=json.loads(boundary_path.read_bytes())
    assert boundary['governing_scope']=='bfs/PAPER_PROOF_SCOPE.json'
    assert boundary['model_decision']==boundary_config['model_decision']
    assert hashlib.sha256((ROOT/boundary['model_decision']).read_bytes()).hexdigest()==boundary['model_decision_sha256']
    assert boundary['mathematical_scope_change_proves_no_claim']
    assert not boundary['accepted_Lean_sources_changed'] and not boundary['old_receipts_relabelled']
    assert not boundary['whole_paper_verified'] and not boundary['drafts_have_new_proof_credit']
    assert not boundary['concrete_per_field_encoding_is_a_completion_requirement']
    assert not boundary['lower_level_proof_existence_creates_new_gate']
    assert boundary['primitive_laws_are_not_total_algorithm_cost_assumptions']
    assert boundary['excluded_without_separate_authorization']==config['excluded_without_separate_authorization']
    entry=boundary['entry_evidence']
    assert hashlib.sha256((ROOT/entry['path']).read_bytes()).hexdigest()==entry['sha256']
    assert hashlib.sha256((ROOT/entry['raw_result']).read_bytes()).hexdigest()==entry['raw_result_sha256']
    entry_result=json.loads((ROOT/entry['raw_result']).read_bytes())
    assert entry_result['status']=='passed_source_bound_types_axioms_imported_kernel'
    assert len(entry_result['source_sha256'])==entry['source_modules']
    assert len(entry_result['theorem_names'])==entry['declarations']
    assert len(closures)>=entry['whole_claim_closures']
    assert [p['id'] for p in boundary['dynamic_packets']]==['D1','D2','D3','D4']
    for packet in boundary['dynamic_packets']:
        assert packet['obligation_ids'] and set(packet['obligation_ids'])<=task_ids
        assert packet['paper_claim_ids'] and set(packet['paper_claim_ids'])<=ids
        component=packet.get('component_evidence')
        completion=packet.get('completion_evidence')
        operational=packet.get('operational_evidence')
        expected_phase=packet.get('expected_phase_evidence')
        source_entry=packet.get('source_entry_evidence')
        head_phase=packet.get('head_phase_evidence')
        fringe_phase=packet.get('fringe_phase_evidence')
        leaf_fringe_phase=packet.get('leaf_fringe_phase_evidence')
        reclaim_phase=packet.get('reclaim_phase_evidence')
        prepare_phase=packet.get('prepare_phase_evidence')
        boundary_query_phase=packet.get('boundary_query_phase_evidence')
        boundary_repair_phase=packet.get('boundary_repair_phase_evidence')
        deferred_resume_phase=packet.get('deferred_resume_phase_evidence')
        stored_resume_phase=packet.get('stored_resume_phase_evidence')
        active_join_phase=packet.get('active_join_phase_evidence')
        cleanup_tail_phase=packet.get('cleanup_tail_phase_evidence')
        boundary_join_phase=packet.get('boundary_join_phase_evidence')
        cache_join_phase=packet.get('cache_join_phase_evidence')
        history_time_phase=packet.get('history_time_evidence')
        registration_mean_phase=packet.get('registration_mean_evidence')
        registration_batch_phase=packet.get('registration_batch_evidence')
        initial_search_phase=packet.get('initial_search_evidence')
        initial_discovery_phase=packet.get('initial_discovery_evidence')
        initializer_phase=packet.get('initializer_composition_evidence')
        active_scratch_phase=packet.get('active_next_call_scratch_evidence')
        assert packet['status']==('proved_required_component_exit' if completion else
            'in_progress_component_checked_full_exit_open' if component or operational else 'open_no_new_proof_claimed')
        if operational:
            assert packet['id'] in {'D2','D3'}
            import sys
            sys.path.insert(0,str(ROOT/'bfs/formal/paper'))
            from math_round import verify_accepted_record
            operational_path=ROOT/operational['path']
            assert hashlib.sha256(operational_path.read_bytes()).hexdigest()==operational['sha256']
            joined=verify_accepted_record(operational_path)
            assert {'DynamicLexBFS.PaperCachedStored.active_eq','DynamicLexBFS.PaperGrowingStored.step_correct_bound',
                    'DynamicLexBFS.PaperStoredHistory.run_exists','DynamicLexBFS.PaperStoredHistory.run_unique',
                    'DynamicLexBFS.PaperStoredHistory.initialized_run'}<=set(joined['new_theorems'])
        if expected_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            phase_path=ROOT/expected_phase['path']
            assert hashlib.sha256(phase_path.read_bytes()).hexdigest()==expected_phase['sha256']
            phase=verify_accepted_record(phase_path)
            assert {'DynamicLexBFS.PaperSuffixMeanProgram.source_finish',
                    'DynamicLexBFS.PaperSuffixRunMean.correct_mean',
                    'DynamicLexBFS.PaperSuffixResetMean.correct_mean',
                    'DynamicLexBFS.PaperSuffixFinishMean.correct_mean'}<=set(phase['new_theorems'])
        if source_entry:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            entry_path=ROOT/source_entry['path']
            assert hashlib.sha256(entry_path.read_bytes()).hexdigest()==source_entry['sha256']
            checked_entry=verify_accepted_record(entry_path)
            assert {'DynamicLexBFS.PaperActiveSuffixEntry.derive',
                    'DynamicLexBFS.PaperActiveSuffixEntry.shortest_bound',
                    'DynamicLexBFS.PaperActiveSuffixEntry.word_domains',
                    'DynamicLexBFS.PaperActiveSuffixEntry.phase_mean'}<=set(checked_entry['new_theorems'])
        if head_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            head_path=ROOT/head_phase['path']
            assert hashlib.sha256(head_path.read_bytes()).hexdigest()==head_phase['sha256']
            checked_head=verify_accepted_record(head_path)
            assert {'DynamicLexBFS.PaperHeadMean.test_mean',
                    'DynamicLexBFS.PaperHeadMean.old_facts',
                    'DynamicLexBFS.PaperHeadMean.correct_mean',
                    'DynamicLexBFS.PaperHeadMean.edit_correct_mean'}<=set(checked_head['new_theorems'])
        if fringe_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            fringe_path=ROOT/fringe_phase['path']
            assert hashlib.sha256(fringe_path.read_bytes()).hexdigest()==fringe_phase['sha256']
            checked_fringe=verify_accepted_record(fringe_path)
            assert {'DynamicLexBFS.PaperFringeMean.walk_meaning',
                    'DynamicLexBFS.PaperFringeMean.batch_meaning',
                    'DynamicLexBFS.PaperFringeMean.reset_empty',
                    'DynamicLexBFS.PaperFringeMean.correct',
                    'DynamicLexBFS.PaperFringeMean.stored_mean'}<=set(checked_fringe['new_theorems'])
        if leaf_fringe_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            leaf_path=ROOT/leaf_fringe_phase['path']
            assert hashlib.sha256(leaf_path.read_bytes()).hexdigest()==leaf_fringe_phase['sha256']
            checked_leaf=verify_accepted_record(leaf_path)
            assert {'DynamicLexBFS.PaperLeafFringeMean.source_pairs',
                    'DynamicLexBFS.PaperLeafFringeMean.locate_mean',
                    'DynamicLexBFS.PaperLeafFringeMean.leaves_mean',
                    'DynamicLexBFS.PaperLeafFringeMean.reconstruct_mean'}<=set(checked_leaf['new_theorems'])
        if reclaim_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            reclaim_path=ROOT/reclaim_phase['path']
            assert hashlib.sha256(reclaim_path.read_bytes()).hexdigest()==reclaim_phase['sha256']
            checked_reclaim=verify_accepted_record(reclaim_path)
            assert {'DynamicLexBFS.PaperReclaimMeanBase.erase_mean',
                    'DynamicLexBFS.PaperReclaimMean.clear_mean',
                    'DynamicLexBFS.PaperReclaimMean.supported_clear_mean',
                    'DynamicLexBFS.PaperCollapseMean.collapse_mean',
                    'DynamicLexBFS.PaperCollapseMean.supported_collapse_mean'}<=set(checked_reclaim['new_theorems'])
        if prepare_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            prepare_path=ROOT/prepare_phase['path']
            assert hashlib.sha256(prepare_path.read_bytes()).hexdigest()==prepare_phase['sha256']
            checked_prepare=verify_accepted_record(prepare_path)
            assert {'DynamicLexBFS.PaperCutMeanDomains.cut_keys',
                    'DynamicLexBFS.PaperCutMeanDomains.fringe_growth',
                    'DynamicLexBFS.PaperCutCollectMean.collect_mean',
                    'DynamicLexBFS.PaperDrainMean.program_correct',
                    'DynamicLexBFS.PaperDrainMean.drain_mean',
                    'DynamicLexBFS.PaperPrepareMean.reconstruction_mean_growth',
                    'DynamicLexBFS.PaperPrepareMean.prepare_mean'}<=set(checked_prepare['new_theorems'])
        if boundary_query_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            query_path=ROOT/boundary_query_phase['path']
            assert hashlib.sha256(query_path.read_bytes()).hexdigest()==boundary_query_phase['sha256']
            checked_query=verify_accepted_record(query_path)
            assert {'DynamicLexBFS.PaperBoundaryQuery.target_correct',
                    'DynamicLexBFS.PaperBoundaryQuery.event_correct',
                    'DynamicLexBFS.PaperBoundaryQuery.slots_correct',
                    'DynamicLexBFS.PaperBoundaryQuery.query_correct',
                    'DynamicLexBFS.PaperBoundaryQuery.query_mean',
                    'DynamicLexBFS.PaperBoundaryQuery.recorded_source',
                    'DynamicLexBFS.PaperPreparedBoundary.pending_domains',
                    'DynamicLexBFS.PaperPreparedBoundary.prepared_discovery_mean'}<=set(checked_query['new_theorems'])
        if boundary_repair_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            repair_path=ROOT/boundary_repair_phase['path']
            assert hashlib.sha256(repair_path.read_bytes()).hexdigest()==boundary_repair_phase['sha256']
            checked_repair=verify_accepted_record(repair_path)
            assert {'DynamicLexBFS.PaperBoundaryForkMean.program_correct',
                    'DynamicLexBFS.PaperBoundaryForkMean.fork_mean',
                    'DynamicLexBFS.PaperBoundarySurgeryMean.surgery_mean',
                    'DynamicLexBFS.PaperBoundaryApplyMean.apply_mean',
                    'DynamicLexBFS.PaperBoundarySeedMean.seed_mean',
                    'DynamicLexBFS.PaperBoundarySeedMean.assembled_domains',
                    'DynamicLexBFS.PaperBoundaryCorrectMean.prepared_source_mean',
                    'DynamicLexBFS.PaperBoundaryCorrectMean.correct_mean'}<=set(checked_repair['new_theorems'])
        if deferred_resume_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            deferred_path=ROOT/deferred_resume_phase['path']
            assert hashlib.sha256(deferred_path.read_bytes()).hexdigest()==deferred_resume_phase['sha256']
            checked_deferred=verify_accepted_record(deferred_path)
            assert {'DynamicLexBFS.PaperDeferredOrderMean.links_correct',
                    'DynamicLexBFS.PaperDeferredOrderMean.writes_mean',
                    'DynamicLexBFS.PaperDeferredOrderMean.prepare_mean',
                    'DynamicLexBFS.PaperDeferredOrderMean.context_position',
                    'DynamicLexBFS.PaperDeferredOrderEntry.derive',
                    'DynamicLexBFS.PaperDeferredResumeMean.correct_mean'}<=set(checked_deferred['new_theorems'])
        if stored_resume_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            stored_path=ROOT/stored_resume_phase['path']
            assert hashlib.sha256(stored_path.read_bytes()).hexdigest()==stored_resume_phase['sha256']
            checked_stored=verify_accepted_record(stored_path)
            assert {'DynamicLexBFS.PaperBankProgram.correct_mean',
                    'DynamicLexBFS.PaperDoneVisited.recorded_visited',
                    'DynamicLexBFS.PaperStoredSearchWork.bound',
                    'DynamicLexBFS.PaperStoredSearchWord.finish_correct',
                    'DynamicLexBFS.PaperStoredSearchMean.correct_mean',
                    'DynamicLexBFS.PaperStoredResumeSource.correct_counters',
                    'DynamicLexBFS.PaperStoredResumeSource.start_entry',
                    'DynamicLexBFS.PaperStoredResumeMean.correct_mean'}<=set(checked_stored['new_theorems'])
        if active_join_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            joined_path=ROOT/active_join_phase['path']
            assert hashlib.sha256(joined_path.read_bytes()).hexdigest()==active_join_phase['sha256']
            checked_joined=verify_accepted_record(joined_path)
            assert {'DynamicLexBFS.PaperLiveCursor.correct',
                    'DynamicLexBFS.PaperLiveEnumeration.residue_correct',
                    'DynamicLexBFS.PaperActiveGatherMean.correct_mean',
                    'DynamicLexBFS.PaperActiveJoinHead.correct_mean',
                    'DynamicLexBFS.PaperActiveJoinSource.suffix',
                    'DynamicLexBFS.PaperActiveJoinSource.parameters',
                    'DynamicLexBFS.PaperActiveJoinMean.correct_mean'}<=set(checked_joined['new_theorems'])
        if cleanup_tail_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            cleanup_path=ROOT/cleanup_tail_phase['path']
            assert hashlib.sha256(cleanup_path.read_bytes()).hexdigest()==cleanup_tail_phase['sha256']
            checked_cleanup=verify_accepted_record(cleanup_path)
            assert {'DynamicLexBFS.PaperCleanupBucketsMean.fill_meaning',
                    'DynamicLexBFS.PaperCleanupBucketsMean.build_correct_mean',
                    'DynamicLexBFS.PaperCleanupRunMean.step_correct_mean',
                    'DynamicLexBFS.PaperCleanupRunMean.correct_mean',
                    'DynamicLexBFS.PaperCleanupTailSource.derive',
                    'DynamicLexBFS.PaperCleanupTailSource.before_frontier',
                    'DynamicLexBFS.PaperCleanupTailMean.correct_mean',
                    'DynamicLexBFS.PaperCleanupJoinMean.correct_mean'}<=set(checked_cleanup['new_theorems'])
        if boundary_join_phase:
            assert packet['id']=='D2'
            from math_round import verify_accepted_record
            boundary_path=ROOT/boundary_join_phase['path']
            assert hashlib.sha256(boundary_path.read_bytes()).hexdigest()==boundary_join_phase['sha256']
            checked_boundary=verify_accepted_record(boundary_path)
            assert {'DynamicLexBFS.PaperBoundaryFillMean.advance_source',
                    'DynamicLexBFS.PaperBoundaryFillMean.advance_work',
                    'DynamicLexBFS.PaperBoundaryFillMean.program_meaning',
                    'DynamicLexBFS.PaperBoundaryFillMean.correct_mean',
                    'DynamicLexBFS.PaperBoundaryJoinSource.body_shape',
                    'DynamicLexBFS.PaperBoundaryJoinSource.model',
                    'DynamicLexBFS.PaperBoundaryJoinSource.derive',
                    'DynamicLexBFS.PaperBoundaryJoinMean.correct_mean'}<=set(checked_boundary['new_theorems'])
        if cache_join_phase:
            assert packet['id']=='D2' and completion==cache_join_phase
            from math_round import verify_accepted_record
            cache_path=ROOT/cache_join_phase['path']
            assert hashlib.sha256(cache_path.read_bytes()).hexdigest()==cache_join_phase['sha256']
            checked_cache=verify_accepted_record(cache_path)
            assert {'DynamicLexBFS.PaperCacheJoinState.raw_shape',
                    'DynamicLexBFS.PaperCacheJoinState.raw_machine',
                    'DynamicLexBFS.PaperCacheJoinSource.correct',
                    'DynamicLexBFS.PaperCacheJoinCounters.finish_growth',
                    'DynamicLexBFS.PaperCacheJoinCounters.actual_growth',
                    'DynamicLexBFS.PaperCacheJoinPhases.up',
                    'DynamicLexBFS.PaperCacheJoinPhases.down',
                    'DynamicLexBFS.PaperCacheJoinPhases.normalize',
                    'DynamicLexBFS.PaperCacheJoinMean.correct_mean'}<=set(checked_cache['new_theorems'])
        if history_time_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            timed_path=ROOT/history_time_phase['path']
            assert hashlib.sha256(timed_path.read_bytes()).hexdigest()==history_time_phase['sha256']
            timed=verify_accepted_record(timed_path)
            assert {'DynamicLexBFS.PaperPrimitiveTime.initialized_law',
                    'DynamicLexBFS.PaperPrimitiveTime.charge_mean',
                    'DynamicLexBFS.PaperPrimitiveTime.charge_join',
                    'DynamicLexBFS.PaperHistoryAccounting.from_run',
                    'DynamicLexBFS.PaperHistoryAccounting.to_run',
                    'DynamicLexBFS.PaperHistoryAccounting.registration_work',
                    'DynamicLexBFS.PaperHistoryTime.step_correct_mean',
                    'DynamicLexBFS.PaperHistoryTime.inert_arc_mean',
                    'DynamicLexBFS.PaperHistoryTime.run_mean',
                    'DynamicLexBFS.PaperHistoryTime.registration_block',
                    'DynamicLexBFS.PaperHistoryTime.initialized_mean'}<=set(timed['new_theorems'])
            assert packet['history_time_is_conditional_model_lift']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if registration_mean_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            registration_path=ROOT/registration_mean_phase['path']
            assert hashlib.sha256(registration_path.read_bytes()).hexdigest()==registration_mean_phase['sha256']
            registration=verify_accepted_record(registration_path)
            assert registration['new_declarations']==14
            assert {'DynamicLexBFS.PaperRegistrationPart.memo_transport',
                    'DynamicLexBFS.PaperRegistrationPart.node_memo',
                    'DynamicLexBFS.PaperRegistrationPart.map_memo',
                    'DynamicLexBFS.PaperRegistrationPart.member_correct',
                    'DynamicLexBFS.PaperRegistrationPart.correct',
                    'DynamicLexBFS.PaperRegistrationRoot.correct',
                    'DynamicLexBFS.PaperRegistrationDomain.cache_domains',
                    'DynamicLexBFS.PaperRegistrationDomain.ensure_native',
                    'DynamicLexBFS.PaperRegistrationDomain.ensure_payload',
                    'DynamicLexBFS.PaperRegistrationEntry.probe_correct',
                    'DynamicLexBFS.PaperRegistrationEntry.branch_correct',
                    'DynamicLexBFS.PaperRegistrationEntry.fresh_correct',
                    'DynamicLexBFS.PaperRegistrationEntry.program_correct',
                    'DynamicLexBFS.PaperRegistrationMean.ensure_correct_mean'}==set(registration['new_theorems'])
            assert packet['registration_mean_has_explicit_old_entry_domains']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if registration_batch_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            batch_path=ROOT/registration_batch_phase['path']
            assert hashlib.sha256(batch_path.read_bytes()).hexdigest()==registration_batch_phase['sha256']
            batch=verify_accepted_record(batch_path)
            assert batch['new_declarations']==10
            assert {'DynamicLexBFS.PaperRegistrationBatchSource.machine_growth',
                    'DynamicLexBFS.PaperRegistrationBatchSource.ensure_growth',
                    'DynamicLexBFS.PaperRegistrationBatchSource.growth',
                    'DynamicLexBFS.PaperRegistrationBatchSource.native',
                    'DynamicLexBFS.PaperRegistrationBatchSource.correct',
                    'DynamicLexBFS.PaperRegistrationBatchSource.universe_history',
                    'DynamicLexBFS.PaperRegistrationBatchSource.traced',
                    'DynamicLexBFS.PaperRegistrationBatch.correct',
                    'DynamicLexBFS.PaperRegistrationBatchMean.correct_mean',
                    'DynamicLexBFS.PaperRegistrationBatchMean.nonempty_linear'}==set(batch['new_theorems'])
            assert packet['registration_batch_derives_intermediate_models_and_margins']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if initial_search_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            initial_path=ROOT/initial_search_phase['path']
            assert hashlib.sha256(initial_path.read_bytes()).hexdigest()==initial_search_phase['sha256']
            initial=verify_accepted_record(initial_path)
            assert initial['new_declarations']==15
            assert {'DynamicLexBFS.PaperInitialSearchFacts.positive',
                    'DynamicLexBFS.PaperInitialSearchFacts.count_bound',
                    'DynamicLexBFS.PaperInitialSearchFacts.root_degree',
                    'DynamicLexBFS.PaperInitialSearchFacts.neighbor_labels',
                    'DynamicLexBFS.PaperInitialSearchFacts.seed_done',
                    'DynamicLexBFS.PaperInitialSearchFacts.seed_visited',
                    'DynamicLexBFS.PaperInitialSearchFacts.seed_counters',
                    'DynamicLexBFS.PaperInitialSearchFacts.root_ready',
                    'DynamicLexBFS.PaperInitialSearchFacts.tail_bound',
                    'DynamicLexBFS.PaperInitialSearchFacts.output',
                    'DynamicLexBFS.PaperInitialSearchFacts.semantic',
                    'DynamicLexBFS.PaperInitialSearchSeed.models',
                    'DynamicLexBFS.PaperInitialSearchSeed.correct',
                    'DynamicLexBFS.PaperInitialSearchRun.correct',
                    'DynamicLexBFS.PaperInitialSearchMean.correct_mean'}==set(initial['new_theorems'])
            assert packet['initial_search_constructs_fresh_certificate_done_models']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if initial_discovery_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            discovery_path=ROOT/initial_discovery_phase['path']
            assert hashlib.sha256(discovery_path.read_bytes()).hexdigest()==initial_discovery_phase['sha256']
            discovery=verify_accepted_record(discovery_path)
            assert discovery['new_declarations']==12
            assert {'DynamicLexBFS.PaperInitialDiscoveryHit.frontier',
                    'DynamicLexBFS.PaperInitialDiscoveryHit.correct_mean',
                    'DynamicLexBFS.PaperInitialDiscoveryRow.frontier',
                    'DynamicLexBFS.PaperInitialDiscoveryRow.correct_mean',
                    'DynamicLexBFS.PaperInitialDiscoveryRun.correct_mean',
                    'DynamicLexBFS.PaperInitialDiscoverySeed.empty_owner',
                    'DynamicLexBFS.PaperInitialDiscoverySeed.empty_row',
                    'DynamicLexBFS.PaperInitialDiscoverySeed.empty_row_closed',
                    'DynamicLexBFS.PaperInitialDiscoverySeed.initial_projection',
                    'DynamicLexBFS.PaperInitialDiscoverySeed.correct_mean',
                    'DynamicLexBFS.PaperInitialDiscoveryMean.correct_mean',
                    'DynamicLexBFS.PaperInitialDiscoveryMean.computed_mean'}==set(discovery['new_theorems'])
            assert packet['initial_discovery_constructs_root_and_derives_pivot_readiness']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if initializer_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            initializer_path=ROOT/initializer_phase['path']
            assert hashlib.sha256(initializer_path.read_bytes()).hexdigest()==initializer_phase['sha256']
            initializer=verify_accepted_record(initializer_path)
            assert initializer['new_declarations']==45 and initializer['complete_initializer_proved']
            assert not initializer['complete_initialized_history_proved']
            assert {'DynamicLexBFS.PaperInitializerMean.correct_mean',
                    'DynamicLexBFS.PaperInitializerMean.cache_mean',
                    'DynamicLexBFS.PaperInitializerMemoRun.correct',
                    'DynamicLexBFS.PaperInitializerSource.machine'}<=set(initializer['new_theorems'])
            assert packet['initializer_matches_prehelper_algorithm_and_complete_target']
            assert packet['initializer_derives_next_call_state_and_empty_scratch']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if active_scratch_phase:
            assert packet['id']=='D3' and not completion
            from math_round import verify_accepted_record
            scratch_path=ROOT/active_scratch_phase['path']
            assert hashlib.sha256(scratch_path.read_bytes()).hexdigest()==active_scratch_phase['sha256']
            scratch=verify_accepted_record(scratch_path)
            assert scratch['new_declarations']==18 and scratch['complete_active_next_call_scratch_proved']
            assert not scratch['complete_D3_proved']
            assert {'DynamicLexBFS.PaperCallScratchCache.correct_mean',
                    'DynamicLexBFS.PaperCallScratchCorrect.correct_mean',
                    'DynamicLexBFS.PaperCallScratchResume.correct_mean'}<=set(scratch['new_theorems'])
            assert packet['active_next_call_scratch_derived_from_paid_reset']
            assert packet['complete_BFS_request_trace_instantiated'] is False
        if completion and packet['id']=='D1':
            import sys
            sys.path.insert(0,str(ROOT/'bfs/formal/paper'))
            from math_round import verify_accepted_record
            completed_path=ROOT/completion['path']
            assert hashlib.sha256(completed_path.read_bytes()).hexdigest()==completion['sha256']
            completed=verify_accepted_record(completed_path)
            assert {'DynamicLexBFS.PaperActiveStored.update_correct_bound',
                    'DynamicLexBFS.PaperHeadStored.same_tree','DynamicLexBFS.PaperHeadStored.complete_bound',
                    'DynamicLexBFS.PaperBoundaryCost.resume_correct','DynamicLexBFS.PaperBoundaryCost.trim_correct'}<=set(completed['new_theorems'])
        if completion:
            assert packet['id'] in {'D1','D2'}
            if packet['id']=='D2':
                assert cache_join_phase==completion
        assert packet['maximum_submissions_per_unchanged_approach']==6
        assert packet['required_result'] and packet['remaining_proof'] and packet['acceptance']
        for theorem in packet['existing_support']:
            assert 'DynamicLexBFS.'+theorem in entry_result['theorem_names'], theorem
        if component:
            assert packet['id']=='D1'
            component_path=ROOT/component['path']
            assert hashlib.sha256(component_path.read_bytes()).hexdigest()==component['sha256']
            checked=json.loads(component_path.read_bytes())
            assert checked['status']=='accepted_same_first_hit_suffix_and_paid_scratch_reset'
            assert not checked['full_expected_runtime_proved'] and not checked['whole_paper_verified']
            raw_path=ROOT/checked['result_path']
            assert hashlib.sha256(raw_path.read_bytes()).hexdigest()==checked['result_sha256']
            raw=json.loads(raw_path.read_bytes())
            assert raw['status']=='passed_source_bound_types_axioms_imported_kernel'
            assert raw['kernel']['fresh'] and raw['kernel']['includes_imports'] and raw['kernel']['status']=='passed'
            frozen_path=ROOT/checked['sources_path']
            assert hashlib.sha256(frozen_path.read_bytes()).hexdigest()==checked['sources_sha256']
            frozen=json.loads(frozen_path.read_bytes())
            assert raw['source_sha256']=={m:e['sha256'] for m,e in frozen['sources'].items()}
            assert checked['new_declarations']==len(checked['new_theorems'])==19
            for theorem in checked['new_theorems']:
                assert theorem in raw['theorem_names'] and set(raw['axioms'][theorem])<={'propext','Classical.choice','Quot.sound'}
            for item in frozen['sources'].values():
                assert hashlib.sha256((ROOT/'bfs/formal/paper'/item['path']).read_bytes()).hexdigest()==item['sha256']
            for filename,key in [('PaperTypes.log','type_log_sha256'),('PaperAxioms.log','axiom_log_sha256')]:
                assert hashlib.sha256(raw_path.with_name(filename).read_bytes()).hexdigest()==raw[key]
            assert hashlib.sha256(raw_path.with_name('kernel.log').read_bytes()).hexdigest()==raw['kernel']['log_sha256']
    for task in boundary['other_required_work']:
        assert set(task['obligation_ids'])<=task_ids
        assert set(task.get('paper_claim_ids',[]))<=ids
    for draft in boundary['drafts']:
        path=ROOT/draft['path']
        assert hashlib.sha256(path.read_bytes()).hexdigest()==draft['sha256']
        assert len(path.read_bytes().splitlines())==draft['physical_lines']<=10000
        assert draft['status']=='unverified_draft_not_in_accepted_audit_roots'
        assert not draft['completion_gate'] and path.stem not in entry_result['source_sha256']
    for promoted in boundary.get('promoted_supporting_drafts',[]):
        from math_round import verify_accepted_record
        import zipfile
        path=ROOT/promoted['path']
        ref=promoted['acceptance'];receipt=ROOT/ref['path']
        assert hashlib.sha256(receipt.read_bytes()).hexdigest()==ref['sha256']
        checked=verify_accepted_record(receipt)
        frozen=json.loads((ROOT/checked['sources_path']).read_bytes())
        assert path.stem in frozen['sources'] and not promoted['completion_gate']
        assert hashlib.sha256(path.read_bytes()).hexdigest()==promoted['current_sha256']==frozen['sources'][path.stem]['sha256']
        assert len(path.read_bytes().splitlines())==promoted['current_physical_lines']<=10000
        archive=ROOT/promoted['original_source_archive']
        assert hashlib.sha256(archive.read_bytes()).hexdigest()==promoted['original_source_archive_sha256']
        with zipfile.ZipFile(archive) as z:
            assert hashlib.sha256(z.read('source/'+path.stem+'.lean')).hexdigest()==promoted['original_sha256']
        assert promoted['status']=='freshly_verified_supporting_source' and path.stem not in entry_result['source_sha256']
    additional_components=[]
    component_registry=ROOT/'bfs/formal/paper/MATH_COMPONENTS.json'
    if component_registry.exists():
        import sys
        sys.path.insert(0,str(ROOT/'bfs/formal/paper'))
        from math_round import verify_accepted_record
        registry=json.loads(component_registry.read_bytes())
        assert registry['schema_version']==1
        for reference in registry['components']:
            path=ROOT/reference['path']
            assert hashlib.sha256(path.read_bytes()).hexdigest()==reference['sha256']
            component=verify_accepted_record(path)
            assert set(component['paper_claim_ids'])<=ids and set(component['obligation_ids'])<=task_ids
            additional_components.append(dict(**reference,card=component['card'],task=component['task'],
                new_declarations=component['new_declarations'],new_theorems=component['new_theorems'],
                paper_claim_ids=component['paper_claim_ids'],obligation_ids=component['obligation_ids'],
                remaining=component['remaining'],closes_full_paper_claim=False))
    obligation_closures=[]
    obligation_registry=ROOT/'bfs/formal/paper/OBLIGATION_CLOSURES.json'
    if obligation_registry.exists():
        from math_round import verify_accepted_record
        reconciled=json.loads(obligation_registry.read_bytes())
        assert reconciled['schema_version']==1 and not reconciled['whole_paper_verified']
        rules={
            'S02.correct':{'DynamicLexBFS.PaperGrowingStored.step_correct_bound','DynamicLexBFS.PaperStoredHistory.initialized_run'},
            'S02.termination':{'DynamicLexBFS.PaperStoredHistory.run_exists','DynamicLexBFS.PaperStoredHistory.run_unique','DynamicLexBFS.PaperStoredHistory.initialized_run'},
            'S03.cost':{'DynamicLexBFS.PaperActiveStored.update_correct_bound','DynamicLexBFS.PaperGrowingStored.arc_correct_bound',
                'DynamicLexBFS.PaperGrowingStored.step_correct_bound','DynamicLexBFS.PaperStoredHistory.run_sound_cost','DynamicLexBFS.PaperStoredHistory.initialized_run'},
            'S04.expectation':{'DynamicLexBFS.PaperTimeClausesMean.initialized_correct_mean','DynamicLexBFS.PaperTimeClausesHistory.calls',
                'DynamicLexBFS.PaperTimeClausesHistory.run_mean','DynamicLexBFS.PaperTimeClausesHistory.registration_mean',
                'DynamicLexBFS.PaperTimeClausesDegrees.initial_volume','DynamicLexBFS.PaperTimeClausesBounds.global_bound'}}
        assert len(reconciled['closures'])==len({c['id'] for c in reconciled['closures']})
        for closure in reconciled['closures']:
            assert closure['id'] in rules and set(closure['theorems'])==rules[closure['id']]
            task=next(t for t in tasks if t['id']==closure['id'])
            assert closure['required_conclusion']==task['required_conclusion']
            assert closure['paper_claim_ids']==task['paper_claim_ids'] and not closure['closes_full_paper_claim']
            ref=closure['component_evidence'];path=ROOT/ref['path']
            assert hashlib.sha256(path.read_bytes()).hexdigest()==ref['sha256']
            checked=verify_accepted_record(path)
            raw=json.loads((ROOT/checked['result_path']).read_bytes())
            assert set(closure['theorems'])<=set(raw['theorem_names'])
            for key in ['model_mapping','inherited_final_model_mapping']:
                item=closure[key]
                assert hashlib.sha256((ROOT/item['path']).read_bytes()).hexdigest()==item['sha256']
            task.update(status='proved_mathematical_obligation_exit',obligation_closure_evidence=closure)
            obligation_closures.append(closure)
        for round_ in rounds:
            if any(t['status']=='proved_mathematical_obligation_exit' for t in round_['obligations']):
                round_['status']=('proved_mathematical_round_exit' if all(t['status']=='proved_mathematical_obligation_exit' for t in round_['obligations'])
                    else 'in_progress_checked_obligation_exits_with_remaining_open_work')
    result = dict(schema_version=2, updated_date=progress['updated_date'] if progress else config['updated_date'], scope=config['goal'],
        scope_definition='bfs/PAPER_PROOF_SCOPE.json', scope_definition_sha256=hashlib.sha256(config_path.read_bytes()).hexdigest(),
        plan='bfs/COMPLETION_PLAN.md', delivery_queue='bfs/PROOF_ROUND_QUEUE.md',
        legacy_completion_ledger={**source, 'sha256': hashlib.sha256(old_bytes).hexdigest()},
        whole_paper_verified=False, scope_change_is_not_claim_closure=True,
        proof_execution_status=('active_mathematical_proof_goal_resumed_2026_11_13' if progress else 'unchanged_by_scope_update_no_solver_started'),
        supporting_component_pin=old['current_component_pin'],
        counts=dict(original_claim_rows=len(claims), required_mathematical_rows=sum(c['required_for_paper_formalization'] for c in claims),
                    scope_classes=dict(sorted(Counter(c['scope_class'] for c in claims).items())),
                    delivery_rounds=len(rounds), major_mathematical_obligations=len(tasks), newly_proved_claims=len(closures),
                    completed_major_mathematical_obligations=len(obligation_closures)),
        rounds=rounds, delivery_obligations=tasks, paper_claims=claims,
        excluded_without_separate_authorization=config['excluded_without_separate_authorization'],
        publication_track=config['publication_track'], legacy_execution_requirements_are_completion_gates=False,
        current_mathematical_progress=progress,
        completion_boundary=dict(path=boundary_config['path'],sha256=hashlib.sha256(boundary_path.read_bytes()).hexdigest(),
            model_decision=boundary['model_decision'],model_decision_sha256=boundary['model_decision_sha256'],
            concrete_per_field_encoding_is_a_completion_requirement=False,
            lower_level_proof_existence_creates_new_gate=False,scope_change_closes_mathematical_claims=False),
        active_mathematical_packets=boundary['dynamic_packets'],additional_mathematical_components=additional_components,
        major_obligation_closures=obligation_closures)
    lines = ['# Mathematical paper-claim ledger', '',
             'Generated from the preserved prior ledger and [the governing paper scope](PAPER_PROOF_SCOPE.json).',
             'Literal claims, prior statuses and proof evidence are preserved. New mathematical closures are recorded separately with fresh receipts; scope correction alone proves no claim.', '',
             f"{len(claims)} original rows; {result['counts']['required_mathematical_rows']} required mathematical rows; eight rounds and 17 major obligations.", '',
             'Backend/ABI/interpreter tasks are supporting material. Their necessary mathematical dependencies',
             'remain in the named algorithmic tasks. The old C01-C10 counts no longer define completion.',
             'Start with [the queue](PROOF_ROUND_QUEUE.md).', '',
             '| Claim | Current role | Round | Prior evidence status | Current mathematical closure |', '| --- | --- | --- | --- | --- |']
    lines += [f"| {c['id']} | {c['scope_class']} | {c['paper_round'] or 'separate'} | {c['status']} | {'proved; fresh source-bound Lean receipt' if c['mathematical_claim_complete'] else c['paper_scope_status']} |" for c in claims]
    if progress:
        lines += ['', '## Current checked mathematical component', '',
                  progress['component_scope'], '',
                  '[Exact model and limits](formal/paper/MODEL.md);',
                  '[source/type/axiom/kernel evidence](formal/paper/current_evidence.json).', '',
                  'Original component note (read under the current task boundary): '+' '.join(progress['missing']), '',
                  ('Closed mathematical claims in the current development: '+', '.join(c['id'] for c in closures)+'. The full expected-time theorem and whole-paper verification remain open.' if closures else 'This component does not close a full paper claim or the expected-time theorem.')]
    lines += ['', 'The [JSON ledger](COMPLETION_LEDGER.json) preserves the literal statements and evidence.',
              'Conjectures stay unproved; refuted originals are retained separately from corrected targets.',
              'The optional component-rebuilding suffix budget is refuted; its corrected separate accounting remains open.',
              'The certificate verifier assumes a supplied replay-valid order, as the manuscript states. Independent alleged-order recognition is not a completion requirement.', '']
    lines += ['## Active mathematical boundary', '',
              'The [task boundary](PAPER_TASK_BOUNDARY.json) requires the same pseudocode trace, actual operation multiplicities, justified expectation and model-level space. Concrete per-field encodings are supporting material; no scope change closes a claim.', '',
              '| Existing packet | Required result | Exact missing proof |', '| --- | --- | --- |']
    lines += [f"| {p['id']} | {p['required_result']} | {p['remaining_proof']} |" for p in boundary['dynamic_packets']]
    if additional_components:
        lines += ['', '## Additional accepted mathematical components', '',
                  'These source-bound component proofs do not close an entire paper claim or supply dictionary expectation/space by assumption.', '']
        for component in additional_components:
            lines += [f"- `{component['card']}`: {component['new_declarations']} new theorems. {component['task']} Evidence: [{component['path'].split('/')[-1]}]({component['path'].removeprefix('bfs/')}). Remaining: {component['remaining']}"]
    if obligation_closures:
        lines += ['', '## Completed mathematical obligation exits', '',
                  'These are exits within the unchanged 17-obligation plan; they are not new whole-paper claims or expected-time/space proofs.', '',
                  '| Obligation | Exact checked scope |', '| --- | --- |']
        lines += [f"| {c['id']} | {c['scope']} |" for c in obligation_closures]
    lines += ['']
    return result, '\n'.join(lines).encode('utf-8')


def main():
    from resource_limits import require_memory_budget
    limits = require_memory_budget(history=True)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    result, table = generate()
    targets = {ROOT/'bfs/COMPLETION_LEDGER.json': encoded(result), ROOT/'bfs/COMPLETION_CLAIMS.md': table}
    for path, data in targets.items():
        if args.check:
            assert path.read_bytes() == data, str(path) + ' is stale'
        else:
            path.write_bytes(data)
    receipt = dict(status='passed_paper_scope_and_ledger_checks', counts=result['counts'],
                   original_claim_text_status_complete_and_evidence_preserved=True,
                   every_major_task_names_paper_claims=True, dependency_graph_acyclic=True,
                   legacy_execution_requirements_are_completion_gates=False,
                   scope_change_is_not_claim_closure=True, new_Lean_proof_credit=len(result['current_mathematical_progress'].get('closed_claim_ids',[])) if result['current_mathematical_progress'] else 0,
                   proof_credit_unit='new whole-claim closures in the current component, not the number of new Lean declarations',
                   current_component_card=(result['additional_mathematical_components'][-1]['card'] if result['additional_mathematical_components'] else None),
                   new_declarations_proved_in_current_card=(result['additional_mathematical_components'][-1]['new_declarations'] if result['additional_mathematical_components'] else
                       result['current_mathematical_progress'].get('new_declarations_proved_in_this_card',0) if result['current_mathematical_progress'] else 0),
                   solver_started=False, old_receipts_relabelled=False, resource_limits=limits,
                   output_sha256={p.relative_to(ROOT).as_posix(): hashlib.sha256(v).hexdigest() for p,v in targets.items()})
    if args.report:
        args.report.write_bytes(encoded(receipt))
    print(json.dumps(receipt['counts'], sort_keys=True))


if __name__ == '__main__':
    main()
