"""Checkpoint independently validated public proofs without final-audit credit."""
from pathlib import Path
import hashlib, json, re, sys, zipfile

H=Path(__file__).resolve().parent; ROOT=H.parents[2]
sys.path.insert(0,str(ROOT/'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()

def read(path): return json.loads(path.read_text(encoding='utf-8-sig'))
def write(path,value): path.write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

n=int(sys.argv[1]);out=H/f'R11_public_component_{n}';spec=read(out/'spec.json');v=read(out/'validation.json')
assert not spec.get('diagnostic_only') and spec.get('promotable',True), 'Diagnostic evidence cannot promote paper proofs'
assert v['status']=='reconciled_public_module_source_types_axioms_not_final_audit'
assert v['source_archive_sha256']==sha(out/'sources.zip') and v['results_archive_sha256']==sha(out/'results.zip')
assert read(out/'observation.json')['unit']['MainPID']=='0'
with zipfile.ZipFile(out/'results.zip') as z:
    data=z.read('component_pass.json');report=json.loads(data)
    assert report['statement_count']==v['statements']==spec['statement_count']
    (out/'component_pass.json').write_bytes(data)
current=dict(attempt=n,modules=spec['dependency_order']+spec['new_modules'],theorem_names=spec['theorem_names'],
             source_sha256=spec['source_sha256'],source_archive=(out/'sources.zip').relative_to(ROOT).as_posix(),
             cache_report=(out/'component_pass.json').relative_to(ROOT).as_posix(),remote_report='component_pass.json',
             remote_folder=spec['remote_folder'],remote_driver='run_r11_public_component.py',driver_sha256=spec['driver_sha256'],
             validation=(out/'validation.json').relative_to(ROOT).as_posix(),validation_sha256=sha(out/'validation.json'),
             named_statements=spec['statement_count'],named_modules=len(spec['theorem_names']),
             full_imported_kernel_invoked=False,new_accepted_proof_credit=0,whole_paper_verified=False)
write(H/'CURRENT_PUBLIC_SOURCE.json',current)
folder=(ROOT/spec['candidate_folder'] if 'candidate_folder' in spec else H/('R11_native_cpu_hash_caller_drafts_2026-11-04' if spec['component']=='hash' else 'R11_native_cpu_stack_drafts_2026-11-04'))
working=folder/('manifest.json' if spec['component']=='hash' else 'DRAFT_MANIFEST.json');m=read(working)
for module in spec['new_modules']:
    p=folder/(module+'.lean');assert sha(p)==spec['source_sha256'][module]
    if spec['component']=='hash':m['sources'][module]['sha256']=sha(p)
    else:m['modules'][module].update(sha256=sha(p),source_sha256=sha(p),compiled=True,source_check=n,
        status='passed_public_module_source_types_axioms_not_final_audit',named_type_and_axiom_metadata_checked=True,
        physical_lines=len(p.read_text(encoding='utf-8').splitlines()),
        theorems=re.findall(r'^theorem ([A-Za-z0-9_]+)',p.read_text(encoding='utf-8'),re.M))
m.update(status='passed_public_module_source_types_axioms_not_final_audit',compiled=True,current_public_check=n,
         latest_attempt=n,latest_complete_source_screen=n,literal_type_and_allowed_axiom_checks_completed=True,
         source_screen_attempt=n,proof_statements_checked=spec['new_statements'],
         failed_modules=[],skipped_modules=[],new_proof_credit=0,whole_paper_verified=False)
if spec['component']=='hash':
    m.setdefault('original_screen_attempt',m.get('screen_attempt'))
    m['screen_attempt']=n
if 'evidence' in m:
    m['historical_incomplete_checkpoint']=m['evidence']
    m['historical_incomplete_checkpoint_sha256']=m['evidence_sha256']
    m.update(evidence=current['validation'],evidence_sha256=current['validation_sha256'])
write(working,m)
hp=H/'PLANNING_HANDOFF.json';h=read(hp);cp=ROOT/h['active_proof_card'];c=read(cp);lo,hi=c['attempt_range']
assert lo<=n<=hi and c['attempts_launched']==list(range(lo,n+1)) and len(c['deliverables'])==6
continuation={
    'hash':'Compile the original supported stack-code tree and callback initialization.',
    'erase_inside':'Compose the distinct outer stored-frame/selected-counter hash plans, complete owned/control erase and actual sequential EraseBoth.',
    'owned_erase':'Compose actual frame installation/capture and single/dual acceptance, then the same Core/Step/initialized History.',
    'frame_finish':'Compose actual owned raw/control put and single/dual acceptance with the checked frame finishes, then the same Core/Step/initialized History.',
    'owned_put':'Compose actual dual success/after-put acceptance and full single/dual Core dispatch, then the same Core/Step/initialized History.',
    'dual_transfer':'Compose actual counter-zero transfer batch and scheduled put/erase, then migrating/single core dispatch and the same Core/Step/initialized History.',
    'core_body':'Compose actual initial frame normalization/bootstrap with the complete physical core body,then the same Core/Step/initialized History;finish stored controller ownership,source costs and simultaneous RAM.',
    'core_entry':'Compose the complete actual physical Core into Step/initialized History;construct the initial graph-to-physical bank/Cache,then finish stored controller/source and simultaneous RAM and whole-update expectation.',
    'step_dispatch':'Finish the actual selector/candidate/preparation frontend and compose this checked dispatch into complete Step/initialized History;retain initial graph representation,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'producer':'Compose the actual preparation/ready frontend after complete ProducerStart,then join checked dispatch into complete Step/initialized History;retain initial graph representation,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'frame_preparation':'Compose actual birth/metadata/install and ready resume after complete preparation,then ready capture/frontend and checked dispatch into Step/initialized History;retain initial graph representation,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'ready_frontend':'Join the actual computed frontend result to checked dispatch into complete Step/initialized History;retain initial graph representation,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'complete_step':'Construct the actual initial graph-to-CPU bank/Cache/physical-stack/soundness/layout state for the checked complete computed update and History;retain whole-history cost,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'initialized_history':'Construct the initial graph-to-CPU bank/ROM Cache/physical stack/layout for the now-checked actual initializer and initialized History;retain whole-history cost,stored controller/source costs,allocated RAM,expectation and whole-paper submission gates.',
    'constructed_start':'Finish costed graph-to-resident-input/initial construction and stored controller/source ownership for the constructed initialized History;retain whole-history cost,host costs,allocated RAM,expectation and whole-paper submission gates.',
    'costed_start':'Finish graph loading and source/AST construction/stored outer controller costs around counted startup and initialized History;retain whole-history/expected graph time,allocated RAM and all paper/submission gates.',
    'history_charge':'C02.3: prove domination of the derived core-reference budget trace by deterministic interior/ABI history work,including any required invariance of auxiliary physical-control fields. C02.2 controller/source/host costs,graph expected time,allocated RAM,ordinary BFS and all paper/submission gates remain.',
    'budget_work':'C02.2: implement,cost or eliminate the complete enclosing source/controller/host operations. C02.3 bounds the actual resident selected charge by deterministic ABI work with a closed universal factor;graph loading/client binding,expected time,allocated RAM,ordinary BFS and all paper/submission gates remain.',
    'controller_branch':'C02.2: finish finite lookup/unlink loop control,all other observations/decodes and source construction;compose the streaming actual initialized history with complete operation accounting. Two lookup-advance host selections alone do not close C02.2. Graph/expectation/RAM/ordinary-BFS/final paper gates remain.',
    'ram_lookup_loop':'C02.2: finish unlink and other control/observations/decodes,source creation and placement,and streaming actual initialized history with complete accounting. Finite lookup structured control and its actual stored-fuel termination/edge charge do not close encoded source placement or C02.2. Graph/expectation/RAM/ordinary-BFS/final paper gates remain.',
    'ram_lookup_factored':'C02.2: finish unlink and other control/observations/decodes,source creation and placement,and streaming actual initialized history with complete accounting. Checked finite lookup structured control and its original counter equation do not close encoded source placement or C02.2. Graph/expectation/RAM/ordinary-BFS/final paper gates remain.',
    'ram_preparation':'C02-B/B3: execute full ready/install using the preserved four-word Made bank and actual prepared frame;then accepted dispatch and inventory. Retain all C02-C/D/E and C03-C10 exits.',
    'ram_producer':'C02-B/B2: compose full frame preparation,then ready/install,accepted dispatch and inventory coverage. Preserve C02-C/D/E source/stream/shared-history/complete-cost exits and C03-C10.',
    'ram_frame_control':'C02-B: accepted handler and remaining producer/candidate/ready/metadata/frame-preparation controls,then full Option(Frame) dispatch and inventory coverage. Retain C02-C/D/E and C03-C10.',
    'ram_observation':'C02-B: finish dispatch and every remaining host/interpreter site;substitute finite word capture/decision/frame output in the actual resident caller. Preserve C02-C/D/E source construction,streaming/shared-call/whole-history and complete cost composition,and C03-C10.',
    'ram_unlink_controller':'C02-B: classify and discharge all remaining decisions,word reads,frame packing and host operations. C02-C/D/E source construction/placement,streaming input/shared call/complete initialized history and complete cost composition remain;all C03-C10 exits remain.',
    'ram_unlink_advance':'C02.2: finish actual unlink descent/depth/unwind and resume control,source construction/placement,all remaining observations,and the streaming initialized history with complete accounting. The finite unlink-advance tree alone does not close C02.2 or graph/expectation/RAM/ordinary-BFS/final paper gates.'
}.get(spec['component'],'Compose the next actual caller and its representation/cost invariant in the enclosing controller; retain the full completion obligations.')
next_action=(f'Public check{n} passed ALL{spec["statement_count"]} named types/allowed axioms;{len(spec["new_modules"])} fresh modules/{spec["new_statements"]} new statements against{len(spec["dependency_order"])} pinned public dependency modules. '
             +spec['scope']+f' NEXT{n+1}: '+continuation+' No remote job remains;no source/space/runtime/paper/CI gate promotion.')
h.update(next_action=next_action,remote_job_terminal_and_progress_fetched=True,no_remote_research_job_expected_at_handoff=True,
         latest_public_source=current,latest_native_development_statements=spec['statement_count'],latest_native_development_modules=len(spec['theorem_names']))
h['public_component_audit'].update(active=False,status='passed_independently_reconciled',validation=current['validation'])
c.update(next_action=next_action,latest_public_check=n,latest_native_development_statements=spec['statement_count'],
         latest_native_development_modules=len(spec['theorem_names']))
c['first_work'][0]=next_action
if spec['component']=='hash':c['exact_specialized_hash_caller_source_checked']=True
elif spec['component']=='stack':c['supported_stack_code_and_initial_callback_source_checked']=True
elif spec['component']=='framed':c['exact_compiled_frame_save_callback_restore_source_checked']=True
elif spec['component']=='lookup_step':c['exact_compiled_lookup_step_and_fuel_source_checked']=True
elif spec['component']=='guard':c['exact_compiled_guard_and_actual_comparison_source_checked']=True
elif spec['component']=='lookup_loop':c['actual_CPU_lookup_profile_with_RAM_fuel_and_visit_charge_source_checked']=True
elif spec['component']=='runtime':c['state_only_CPU_native_target_round_lookup_erasure_source_checked']=True
elif spec['component']=='query':c['same_CPU_fuel_preparation_and_state_only_query_source_checked']=True
elif spec['component']=='mutation':c['same_CPU_stack_callback_overwrite_insert_source_checked']=True
elif spec['component']=='put':c['same_CPU_original_put_guards_branches_and_save_query_source_checked']=True
elif spec['component']=='payload':c['same_CPU_payload_and_bank_put_return_source_checked']=True
elif spec['component']=='bank_front':c['same_CPU_incoming_setup_hash_and_complete_bank_put_source_checked']=True
elif spec['component']=='unlink_round':c['same_CPU_actual_unlink_flow_round_and_RAM_fuel_decrease_source_checked']=True
elif spec['component']=='depth':c['same_CPU_depth_bump_test_and_RAM_fuel_preservation_source_checked']=True
elif spec['component']=='descent':c['same_CPU_original_depth_initializer_and_actual_unlink_descent_source_checked']=True
elif spec['component']=='resume':c['same_CPU_original_resume_branches_and_actual_RAM_depth_preservation_source_checked']=True
elif spec['component']=='unwind':c['same_CPU_complete_initialized_descent_unwind_and_actual_RAM_depth_termination_source_checked']=True
elif spec['component']=='bank_unlink':c['same_CPU_complete_PhysicalBank_unlink_with_both_original_clears_source_checked']=True
elif spec['component']=='erase_front':c['same_CPU_original_erase_search_load_and_all_three_guards_source_checked']=True
elif spec['component']=='owned_front':c['same_CPU_query_search_and_erase_front_owned_input_counter_frame_source_checked']=True
elif spec['component']=='input':c['same_CPU_actual_29_slot_refresh_and_derived_incoming_RAM_observation_source_checked']=True
elif spec['component']=='context_counter':c['same_CPU_actual_context_head_live_counter_sync_for_both_banks_source_checked']=True
elif spec['component']=='bank_frame':c['same_CPU_complete_bank_unlink_weak_frame_and_owned_control_composition_source_checked']=True
elif spec['component']=='materialized':c['same_CPU_intrinsic_bank_entry_materialized_inputs_and_return_counter_moves_source_checked']=True
elif spec['component']=='owned_unlink':c['same_CPU_complete_owned_unlink_actual_preparation_bank_and_counter_finish_source_checked']=True
elif spec['component']=='protected_unlink':c['same_CPU_complete_refresh_saved_variants_and_protected_owned_unlink_source_checked']=True
elif spec['component']=='erase_inside':c['same_CPU_fixed_first_key_Found_and_complete_Inside_all_branches_source_checked']=True
elif spec['component']=='owned_erase':c['same_CPU_complete_owned_ControlErase_EraseBoth_and_direct_stored_core_counter_outcome_source_checked']=True
elif spec['component']=='frame_finish':c['same_CPU_actual_frame_capture_dual_finish_and_complete_single_erase_source_checked']=True
elif spec['component']=='owned_put':c['same_CPU_actual_owned_raw_control_put_preserved_frame_and_complete_single_insertion_source_checked']=True
elif spec['component']=='dual_transfer':c['same_CPU_complete_actual_dual_acceptance_capture_and_PhysicalControl_transfer_source_checked']=True
elif spec['component']=='core_body':c['same_CPU_actual_scheduled_batch_migrating_and_complete_physical_core_body_source_checked']=True
elif spec['component']=='core_entry':c['same_CPU_actual_boot_partial_frame_capture_normalization_and_complete_PhysicalCore_execute_source_checked']=True
elif spec['component']=='step_dispatch':c['same_CPU_actual_entry_protected_Core_return_commit_and_dispatch_source_checked']=True
elif spec['component']=='producer':c['same_CPU_actual_selector_candidate_and_complete_PhysicalProducer_start_source_checked']=True
elif spec['component']=='frame_preparation':c['same_CPU_actual_all_frame_fields_reservation_and_complete_PhysicalPreparation_prepare_source_checked']=True
elif spec['component']=='ready_frontend':c['same_CPU_actual_birth_metadata_ready_and_complete_PhysicalLifecycle_front_source_checked']=True
elif spec['component']=='complete_step':
    c['same_CPU_actual_computed_frontend_dispatch_complete_update_and_returned_frame_source_checked']=True
    c['same_CPU_actual_History_from_valid_sound_initial_state_source_checked']=True
elif spec['component']=='initialized_history':
    c['same_CPU_actual_initializer_derives_sound_frame_and_full_InitializedHistory_source_checked']=True
elif spec['component']=='constructed_start':
    c['same_CPU_constructed_input_RAM_ROMCache_control_owned_and_empty_stack_resident_History_source_checked']=True
elif spec['component']=='costed_start':
    c['same_CPU_executed_metadata_ROM_CPU_startup_selected_count_and_actual_History_source_checked']=True
elif spec['component']=='history_charge':
    c['same_CPU_actual_initialized_History_selected_charge_and_derived_core_reference_budget_trace_source_checked']=True
elif spec['component']=='budget_work':
    c['same_CPU_actual_resident_selected_charge_dominated_by_deterministic_ABI_work_source_checked']=True
elif spec['component']=='controller_branch':
    c['finite_RAM_guard_and_actual_lookup_advance_full_state_exact_selected_charge_source_checked']=True
elif spec['component']=='ram_lookup_loop':
    c['finite_lookup_structured_control_actual_fuel_and_conditional_back_edge_charge_source_checked']=True
elif spec['component']=='ram_lookup_factored':
    c['finite_lookup_structured_control_counter_equation_actual_fuel_and_edge_charge_source_checked']=True
elif spec['component']=='ram_unlink_advance':
    c['finite_actual_unlink_advance_raw_state_and_exact_selected_charge_source_checked']=True
elif spec['component']=='ram_preparation':
    c['full_finite_preparation_CPU_Option_frame_cost_and_saved_Made_source_checked']=True
elif spec['component']=='ram_producer':
    c['actual_selector_to_candidate_word_payload_and_producer_source_checked']=True
elif spec['component']=='ram_frame_control':
    c['actual_full_selector_frame_return_and_rejected_program_source_checked']=True
elif spec['component']=='ram_observation':
    c['actual_single_source_word_capture_finite_decision_and_frame_output_source_checked']=True
elif spec['component']=='ram_unlink_controller':
    c['composed_finite_actual_unlink_state_physical_refinement_fuel_depth_and_selected_edge_charge_source_checked']=True
else:raise AssertionError('Unreviewed component')
write(cp,c)
ledgerp=ROOT/h['itemized_native_cost_round_progress'];ledger=read(ledgerp)
ledger['attempts_launched']=c['attempts_launched']
ledger.update(source_epoch='public_modules',latest_complete_source_screen=n,
              cumulative_candidate_statements=spec['statement_count'],cumulative_candidate_modules=len(spec['theorem_names']),
              nonadditive_new_source_screened_statements=spec['statement_count']-c['source_screen_entry_statements'])
ledger['complete_source_screens']=sorted(set(ledger.get('complete_source_screens',[])+[n]))
ledger['complete_source_screens_this_round']=[p for p in ledger['complete_source_screens'] if lo<=p<=hi]
ledger['public_module_progress']=dict(latest_check=n,named_statements=spec['statement_count'],named_modules=len(spec['theorem_names']),
     compiled_closure_modules=len(current['modules']),new_since_round_entry=spec['statement_count']-c['source_screen_entry_statements'],
     validation=current['validation'],validation_sha256=current['validation_sha256'],accepted_proof_credit=0,
     fresh_whole_paper_source_and_imported_kernel_verified=False)
endpoints={(row['module'],row['theorem']):row for row in ledger.get('public_endpoints',[])}
added=[dict(module=module,theorem=name,source_archive=current['source_archive'],source_entry='source/'+module+'.lean',
     source_sha256=spec['source_sha256'][module],check=n,accepted_proof_credit=0) for module in spec['new_modules'] for name in spec['theorem_names'][module]]
endpoints.update({(row['module'],row['theorem']):row for row in added});ledger['public_endpoints']=list(endpoints.values())
write(ledgerp,ledger);h['itemized_native_cost_round_progress_sha256']=sha(ledgerp);write(hp,h)
p=H/'R11_NATIVE_PUT_HANDOFF.md';s=p.read_text(encoding='utf-8');i=s.index('## Exact next backend action');p.write_text(s[:i]+'## Exact next backend action\n\n'+next_action+'\n',encoding='utf-8')
(folder/'README.md').write_text('# Public-module development proof check passed\n\n'+next_action+'\n',encoding='utf-8')
print(json.dumps(dict(check=n,named_statements=spec['statement_count'],new_statements=spec['new_statements'],closure_modules=len(current['modules']),whole_paper_verified=False)))
