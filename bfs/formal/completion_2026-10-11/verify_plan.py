"""Validate the closure ledger's source pins, inventory and evidence rules.

This checks bookkeeping, not mathematical implication or new Lean proofs.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from evidence_storage import activate_history
activate_history()
import csv
import hashlib
import json
import re
import tarfile
import difflib

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
# Frozen receipt keys/hashes remain unchanged. Private manuscript inputs and
# the generated manuscript diff now live outside the publication tree.
PRIVATE_HISTORY=ROOT/'bfs_paper/private_history'/HERE.relative_to(ROOT)


def read(name):
    return json.loads((HERE/name).read_text(encoding='utf-8'))


def private_input(path):
    # Old receipts retain their original logical input paths. Read the actual
    # relocated private bytes, then compute the hash normally; never replace
    # a missing input with a recorded/expected digest.
    private=ROOT/'bfs_paper/private_history'/path.relative_to(ROOT)
    if not path.is_file() and private.is_file():
        return private
    return path


def sha(path):
    return hashlib.sha256(private_input(path).read_bytes()).hexdigest()


plan=read('PLAN.json')
ledger=read('CLAIM_LEDGER.json')
if (HERE/'R11_native_transfer_card_review_result.json').exists():
    review=read('R11_native_transfer_card_review_result.json')
    oldcard=read('R11_native_transfer_schedule_RAM_review_578.json')
    successor=read('R11_native_batch_core_RAM_review_590.json')
    assert review['status']=='reviewed_incomplete_full_target_preserved'
    assert review['all_six_original_deliverables_preserved'] and review['full_deliverables_closed']==0
    assert review['accepted_additional_checks_on_card']==66 and review['accepted_attempt']==588
    assert oldcard['bounded_card_review_performed'] and not oldcard['original_full_target_achieved']
    assert oldcard['attempts_launched']==list(range(578,590))
    assert successor['deliverables']==oldcard['deliverables'] and len(successor['deliverables'])==6
    assert successor['attempt_range']==[590,595] and successor['attempt_limit']==6
    assert successor['attempts_launched']==list(range(590,590+len(successor['attempts_launched'])))
    assert not successor['full_R06_gate'] and not successor['full_R11_gate'] and not successor['whole_paper_verified']
    for n,outcome in review['prior_attempt_statuses'].items():
        if outcome=='failed':
            progress=HERE/f'R11_native_component_failed_{n}/progress.json'
        else:
            receipt=read({578:'R11_native_owned_dual_audit_receipt.json',588:'R11_native_owned_transfer_audit_receipt.json'}[int(n)])
            progress=(ROOT/receipt['report']).parent/'progress.json'
        assert sha(progress)==review['evidence'][n]['progress_sha256']
        assert json.loads(progress.read_text())['status']==outcome
    if (HERE/'R11_batch_progress_590.json').exists():
        pending=read('R11_batch_progress_590.json')
        spec=read('R06_R11_remote_590_spec.json')
        cfg=read('R11_native_owned_batch_acceptance_config.json')
        assert pending['preflight']['status']=='passed_not_acceptance'
        assert pending['preflight']['imports_from_accepted_attempt']==588
        assert set(pending['preflight']['modules'])==set(cfg['new_module_theorems'])
        assert pending['new_proof_credit']==0 and not pending['whole_paper_verified']
        assert pending['driver_sha256']==sha(HERE/'run_r06_r11_remote_590.py')
        assert pending['source_archive_sha256']==spec['archive_sha256']
        for module,digest in pending['new_source_sha256'].items():
            assert sha(HERE/'R11_native_batch_drafts'/(module+'.lean'))==digest
            staged=ROOT/'tmp/bfs_full_lean_2026-10-03/draft_graph_1976'/(module+'.lean')
            if staged.exists():assert sha(staged)==digest
        assert (len(spec['new_modules']),len(spec['source_sha256']),len(spec['cached_dependency_olean_sha256']))==(294,678,384)
if (HERE/'R11_native_batch_card_review_result.json').exists():
    batch_review=read('R11_native_batch_card_review_result.json')
    batch_card=read('R11_native_batch_core_RAM_review_590.json')
    frame_card=read('R11_native_frame_core_RAM_review_596.json')
    assert batch_review['status']=='reviewed_incomplete_full_target_preserved'
    assert batch_review['accepted_additional_checks_on_card']==31 and batch_review['accepted_checks']==3038
    assert batch_review['all_six_original_deliverables_preserved'] and batch_review['full_deliverables_closed']==0
    assert batch_card['bounded_card_review_performed'] and batch_card['attempts_launched']==list(range(590,596))
    assert frame_card['deliverables']==batch_card['deliverables'] and len(frame_card['deliverables'])==6
    assert frame_card['attempt_range']==[596,601] and frame_card['attempt_limit']==6
    assert frame_card['attempts_launched']==list(range(596,596+len(frame_card['attempts_launched'])))
    assert not frame_card['full_R06_gate'] and not frame_card['full_R11_gate'] and not frame_card['whole_paper_verified']
    for attempt,outcome in batch_review['prior_attempt_statuses'].items():
        if outcome=='failed':
            progress_path=HERE/f'R11_native_component_failed_{attempt}/progress.json'
        else:
            receipt=read({590:'R11_native_owned_batch_audit_receipt.json',591:'R11_native_owned_schedule_audit_receipt.json'}[int(attempt)])
            progress_path=(ROOT/receipt['report']).parent/'progress.json'
        assert sha(progress_path)==batch_review['evidence'][attempt]['progress_sha256']
        assert json.loads(progress_path.read_text())['status']==outcome
    if (HERE/'R11_CURRENT_FRAME_SOURCE_SET.json').exists():
        source_set=read('R11_CURRENT_FRAME_SOURCE_SET.json')
        assert source_set['predecessor_attempt']==591 and source_set['accepted_baseline_checks']==3038
        assert source_set['candidate_checks']==sum(e['candidate_checks'] for e in source_set['sources'].values())
        assert source_set['target_checks']==3038+source_set['candidate_checks']
        assert not source_set['whole_paper_verified']
        if source_set['new_proof_credit']:
            accepted_frame=read('R11_native_owned_frame_audit_receipt.json')
            validated_frame=read('R11_native_owned_frame_validation.json')
            assert source_set['status']=='accepted_source_types_axioms_full_kernel_and_independent_validation'
            assert accepted_frame['accepted_attempt']==validated_frame['accepted_attempt']==597
            assert validated_frame['status']=='passed' and accepted_frame['kernel_replay']['status']=='passed'
            assert accepted_frame['new_theorems']==source_set['new_proof_credit']==source_set['candidate_checks']==28
            assert accepted_frame['theorems_checked']==validated_frame['theorem_checks']==source_set['target_checks']
            assert sha(ROOT/accepted_frame['report'])==accepted_frame['report_sha256']
            for module,entry in source_set['sources'].items():assert entry['sha256']==accepted_frame['sources'][module]['sha256']
        else:
            assert source_set['new_proof_credit']==0
        for module,entry in source_set['sources'].items():assert sha(ROOT/entry['path'])==entry['sha256']
if (HERE/'R11_native_frame_card_review_result.json').exists():
    frame_review=read('R11_native_frame_card_review_result.json')
    frame_card=read('R11_native_frame_core_RAM_review_596.json')
    entry_card=read('R11_native_entry_core_RAM_review_602.json')
    assert frame_review['status']=='reviewed_incomplete_full_target_preserved'
    assert frame_review['accepted_additional_checks_on_card']==28 and frame_review['accepted_checks']==3066
    assert frame_review['all_six_original_deliverables_preserved'] and frame_review['full_deliverables_closed']==0
    assert frame_card['bounded_card_review_performed'] and frame_card['attempts_launched']==list(range(596,602))
    assert entry_card['deliverables']==frame_card['deliverables'] and len(entry_card['deliverables'])==6
    assert entry_card['attempt_range']==[602,607] and entry_card['attempt_limit']==6
    assert entry_card['attempts_launched']==list(range(602,602+len(entry_card['attempts_launched'])))
    assert not entry_card['whole_paper_verified'] and not entry_card['full_R06_gate'] and not entry_card['full_R11_gate']
    for attempt,outcome in frame_review['prior_attempt_statuses'].items():
        if outcome=='failed':progress_path=HERE/f'R11_native_component_failed_{attempt}/progress.json'
        else:progress_path=(ROOT/read('R11_native_owned_frame_audit_receipt.json')['report']).parent/'progress.json'
        assert sha(progress_path)==frame_review['evidence'][attempt]['progress_sha256']
        assert json.loads(progress_path.read_text())['status']==outcome
assert plan['round_count']==len(plan['rounds'])==20
assert plan['maximum_focused_attempts_before_explicit_replanning']==60
assert plan['toolchain']=='leanprover/lean4:v4.35.0-rc3'
assert ledger['inputs']==plan['inputs']
assert sha(ROOT/plan['inputs']['lex_path'])==plan['inputs']['lex_sha256']
assert sha(PRIVATE_HISTORY/'arxiv_2604_12370v1.html')==plan['inputs']['arxiv_html_sha256']
assert sha(PRIVATE_HISTORY/'arxiv_2604_12370v1_source.tar')==plan['inputs']['arxiv_source_archive_sha256']
revision_path=ROOT/plan['inputs']['arxiv_revised_path']
assert sha(revision_path)==plan['inputs']['arxiv_revised_sha256']
tex=(ROOT/plan['inputs']['lex_path']).read_text(encoding='utf-8')
labels=set(re.findall(r'\\label\{((?:lem|thm|prop|cor|conj):[^}]+)\}',tex))
recorded={c['id'][4:] for c in ledger['claims'] if c['kind'] in ['labelled_result','conjecture'] and c['paper']=='LexBFS'}
assert labels==recorded and len(labels)==21
assert len({c['id'] for c in ledger['claims']})==len(ledger['claims'])
rounds={r['id']:r for r in plan['rounds']}
assert list(rounds)==[f'R{i:02}' for i in range(1,21)]
lookup={c['id']:c for c in ledger['claims']}
if (HERE/'R05_compaction_architecture_review.json').exists():
    review=read('R05_compaction_architecture_review.json')
    assert lookup['RAM:erase_reuse']['claim']==review['original_claim']
    assert rounds['R05']['acceptance_gate']==review['original_acceptance_gate']
    assert not review['original_mathematical_claim_weakened'] and not review['original_claim_removed']
    assert review['reviewed_total_focused_attempt_limit']==6
    assert rounds['R05']['focused_attempts_used']<=6
    assert [e['attempt'] for e in review['remaining_endpoints']]==[4,5,6]
    assert review['maximum_new_modules_total_in_round']==8
    assert not review['full_gate_passed'] and not review['whole_paper_verified']
    if 'source_snapshot' in review['concrete_candidate']:
        candidate=review['concrete_candidate']
        assert sha(ROOT/candidate['source_snapshot'])==candidate['sha256']
if (HERE/'R03_dependency_review.json').exists():
    review=read('R03_dependency_review.json')
    assert lookup['RAM:reachable_api']['claim']==review['original_all_call_claim']
    assert lookup['RAM:reachable_api']['owner_round']=='R08'
    assert lookup['RAM:restricted_call_simulation']['owner_round']=='R03'
    assert not review['original_mathematical_claim_weakened'] and not review['original_claim_removed']
    frozen_scope=read('scope_manifest.json')
    assert set(frozen_scope['claim_ids'])<=set(lookup)
for c in ledger['claims']:
    assert c['owner_round'] in rounds
    assert c['id'] in rounds[c['owner_round']]['claim_ids']
    for component in c['existing_components']:
        path=ROOT/component['path']
        assert path.exists() and sha(path)==component['sha256']
        text=path.read_text(encoding='utf-8')
        namespace=re.findall(r'^namespace ([\w.]+)\s*$',text,re.M)[0]
        names=[namespace+'.'+n for n in re.findall(r'^theorem ([\w.\']+)',text,re.M)]
        assert names==component['declarations']
    for component in c.get('pending_local_call_context_components',[]):
        path=ROOT/component['source_snapshot']
        assert sha(path)==component['sha256'],component['module']
        names=re.findall(r"^theorem ([\w.']+)",path.read_text(encoding='utf-8'),re.M)
        assert names==component['declarations'] and not component['registered']
    if c['complete']:
        assert c['closure_evidence'],c['id']
        for item in c['closure_evidence']:
            assert item.get('concluding_type') and item.get('audit_receipt'),c['id']
            assert (ROOT/item['audit_receipt']).exists()
if (HERE/'R06_call_composition_review.json').exists():
    review=read('R06_call_composition_review.json')
    if review.get('status')=='passed_actual_measured_bankwork_accounting_full_context_endpoint_open':
        report=json.loads((ROOT/review['local_source_type_axiom_report']).read_text(encoding='utf-8'))
        assert report['status']=='passed_source_closure_literal_types_allowed_axioms'
        assert len(report['statements'])==len(report['axioms'])==14
        assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
        assert not report['fresh_kernel_replay'] and not rounds['R06']['gate_passed']
        assert not set(review['transitive_import_closure'])&set(review['forbidden_imports'])
        for candidate in review['local_candidates']:
            assert sha(ROOT/candidate['source_snapshot'])==report['source_sha256'][candidate['module']]
if (HERE/'R17_numbering_audit_receipt.json').exists():
    receipt=read('R17_numbering_audit_receipt.json')
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_fresh_numbering_dependency_closure_source_types_axioms_kernel'
    assert sha(ROOT/receipt['report'])==receipt['report_sha256']
    assert sha(ROOT/receipt['source_archive'])==receipt['source_archive_sha256']
    assert sha(ROOT/receipt['memory_receipt'])==receipt['memory_receipt_sha256']
    assert report['fresh_dependency_closure_source_build'] and not report['fresh_whole_project_source_build']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh']
    assert len(report['modules'])==18 and len(report['statements'])==len(report['axioms'])==34
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    for component in lookup['BFS:revised:numbering_witness']['existing_components']:
        assert component['sha256']==report['source_sha256'][component['module']]
automatic_receipt_path=HERE/'R06_automatic_producer_audit_receipt.json'
if automatic_receipt_path.exists():
    receipt=json.loads(automatic_receipt_path.read_text(encoding='utf-8'))
    assert receipt['status']=='passed_staged_automatic_producer_and_fixed_metadata_source_types_axioms_kernel'
    combined_sources={};combined_statements={}
    assert len(receipt['stages'])==2
    for stage,expected in zip(receipt['stages'],[(3,32,293,290),(1,7,294,293)]):
        for kind in ['report','source_archive','memory_receipt']:
            assert sha(ROOT/stage[kind])==stage[kind+'_sha256']
        report=json.loads((ROOT/stage['report']).read_text(encoding='utf-8'))
        assert report['status']=='passed' and report['kernel_replay']['status']=='passed'
        assert report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
        assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
        assert (len(report['modules']),len(report['statements']),len(report['dependency_source_sha256']),len(report['cached_dependency_olean_sha256']))==expected
        assert len(report['axioms'])==expected[1] and all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
        for module,digest in combined_sources.items():assert report['dependency_source_sha256'][module]==digest
        combined_sources.update(report['source_sha256']);combined_statements.update(report['statements'])
    assert combined_sources==receipt['source_sha256'] and len(combined_sources)==4 and len(combined_statements)==39
    assert all('historyWork' in combined_statements[name]['statement'] for name in receipt['roots'])
    for module,digest in combined_sources.items():assert sha(HERE/'R06_sources'/f'{module}.lean')==digest
    assert receipt['automatic_target_aware_functional_producer_proved'] and receipt['concrete_two_record_metadata_history_refinement_proved']
    assert not receipt['integrated_hash_charge_proved'] and not receipt['actual_epoch_conditional_distribution_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:hash_family']['complete']
seeded_receipt_path=HERE/'R06_seeded_family_audit_receipt.json'
if seeded_receipt_path.exists():
    receipt=json.loads(seeded_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_constructed_seeded_controller_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==24
    assert len(report['dependency_source_sha256'])==290 and len(report['cached_dependency_olean_sha256'])==288
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all('historyWork' in report['statements'][name]['statement'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['constructed_actual_controller_family_installation_proved'] and receipt['exact_actual_epoch_construction_seed_bindings_proved']
    assert not receipt['automatic_target_aware_request_producer_proved'] and not receipt['integrated_hash_charge_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:hash_family']['complete']
capacity_receipt_path=HERE/'R06_dyadic_history_audit_receipt.json'
if capacity_receipt_path.exists():
    receipt=json.loads(capacity_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_dyadic_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==13
    assert len(report['dependency_source_sha256'])==282 and len(report['cached_dependency_olean_sha256'])==280
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_initialized_dyadic_call_capacities_proved'] and receipt['retired_catalog_capacity_bounds_proved']
    assert not receipt['concrete_hash_family_installation_proved'] and not receipt['integrated_hash_charge_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:hash_family']['complete']
probability_receipt_path=HERE/'R06_hash_probability_audit_receipt.json'
if probability_receipt_path.exists():
    receipt=json.loads(probability_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_uniform_hash_collision_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==30
    assert len(report['dependency_source_sha256'])==231 and len(report['cached_dependency_olean_sha256'])==227
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['uniform_collision_probability_proved'] and receipt['absolute_collision_factor']==2
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['integrated_hash_charge_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:hash_family']['complete']
hash_receipt_path=HERE/'R06_multiply_shift_audit_receipt.json'
if hash_receipt_path.exists():
    receipt=json.loads(hash_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_concrete_hash_arithmetic_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==14
    assert len(report['dependency_source_sha256'])==227 and len(report['cached_dependency_olean_sha256'])==225
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert not receipt['collision_probability_proved'] and not receipt['integrated_hash_charge_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete']
epoch_receipt_path=HERE/'R06_call_epoch_audit_receipt.json'
if epoch_receipt_path.exists():
    receipt=json.loads(epoch_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_call_epoch_source_types_axioms_fresh_kernel'
    assert sha(ROOT/receipt['report'])==receipt['report_sha256']
    assert sha(ROOT/receipt['source_archive'])==receipt['source_archive_sha256']
    assert sha(ROOT/receipt['memory_receipt'])==receipt['memory_receipt_sha256']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==38
    assert len(report['dependency_source_sha256'])==280 and len(report['cached_dependency_olean_sha256'])==276
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete']
bank_hash_receipt_path=HERE/'R06_bank_hash_work_audit_receipt.json'
if bank_hash_receipt_path.exists():
    receipt=json.loads(bank_hash_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_measured_bank_hash_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==34
    assert len(report['dependency_source_sha256'])==298 and len(report['cached_dependency_olean_sha256'])==294
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_bank_hash_execution_proved'] and receipt['initialized_per_call_metadata_proved']
    assert receipt['selected_primitives_per_hash_with_query_write']==12 and receipt['hash_sites_per_input_bound']==40
    assert receipt['added_bank_charge_per_input_bound']==480 and receipt['augmented_old_history_coefficient']==3008
    assert not receipt['integrated_whole_controller_hash_charge_proved'] and not receipt['full_setup_and_producer_charge_proved']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
measured_controller_receipt_path=HERE/'R06_measured_controller_audit_receipt.json'
if measured_controller_receipt_path.exists():
    receipt=json.loads(measured_controller_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_operational_measured_controller_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==3 and len(report['statements'])==len(report['axioms'])==11
    assert len(report['dependency_source_sha256'])==301 and len(report['cached_dependency_olean_sha256'])==298
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['operational_whole_controller_hash_composition_proved']
    assert receipt['initialized_state_and_fixed_metadata_refinement_proved'] and receipt['selected_history_work_identity_proved']
    assert receipt['selected_history_coefficient']==3008 and receipt['hash_sites_per_input_bound']==40
    assert not receipt['full_setup_and_producer_charge_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
word_producer_receipt_path=HERE/'R06_word_producer_audit_receipt.json'
if word_producer_receipt_path.exists():
    receipt=json.loads(word_producer_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_word_producer_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==3 and len(report['statements'])==len(report['axioms'])==12
    assert len(report['dependency_source_sha256'])==304 and len(report['cached_dependency_olean_sha256'])==301
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_word_producer_composition_proved'] and receipt['word_seed_multiplier_capacity_construction_proved']
    assert receipt['word_exponent_selection_proved'] and receipt['selected_producer_work_bound']==134
    assert receipt['selected_history_work_bound_proved'] and receipt['selected_history_coefficient']==3142
    assert receipt['hash_sites_per_input_bound']==40
    review=json.loads((HERE/'R06_word_producer_review.json').read_text(encoding='utf-8'))
    integration=json.loads((HERE/'R06_word_producer_integration_review.json').read_text(encoding='utf-8'))
    assert integration['original_compiler_limit']==integration['commands_used_at_review']==12
    assert integration['additional_compiler_commands_maximum']==4 and integration['reviewed_total_limit']==16
    assert review['original_compiler_commands_maximum']==12 and review['compiler_commands_maximum']==16
    assert 12<review['compiler_commands_used']<=16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,review['compiler_commands_used']+1))
    for module,digest in integration['source_sha256'].items():
        assert receipt['source_sha256'][module]==digest
    assert not receipt['full_setup_and_producer_charge_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
shared_setup_receipt_path=HERE/'R06_shared_setup_audit_receipt.json'
if shared_setup_receipt_path.exists():
    receipt=json.loads(shared_setup_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_shared_preparation_metadata_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==9
    assert len(report['dependency_source_sha256'])==306 and len(report['cached_dependency_olean_sha256'])==304
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['single_preparation_composition_proved'] and receipt['word_ir_metadata_store_proved']
    assert receipt['birth_lane_projection_and_selected_charge_proved'] and receipt['selected_setup_work_bound']==68
    assert receipt['word_ir_store_charge']==5 and receipt['selected_history_coefficient']==3210
    assert receipt['selected_history_work_bound_proved'] and receipt['hash_sites_per_input_bound']==40
    assert not receipt['full_setup_and_producer_charge_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
flat_control_receipt_path=HERE/'R06_flat_control_audit_receipt.json'
if flat_control_receipt_path.exists():
    receipt=json.loads(flat_control_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_reachable_flat_control_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==14
    assert len(report['dependency_source_sha256'])==308 and len(report['cached_dependency_olean_sha256'])==306
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['fixed_word_control_roundtrip_proved'] and receipt['control_payload_words']==15
    assert receipt['word_array_normalization_proved'] and receipt['actual_initialized_representation_proved']
    assert receipt['quiescent_logical_bank_control_bound_proved']
    assert receipt['logical_limit_coefficient']==14 and receipt['logical_control_constant']==15
    assert not receipt['flat_whole_update_execution_proved'] and not receipt['flat_control_program_primitive_charge_proved']
    assert not receipt['simultaneous_physical_peak_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:peak']['complete']
control_frames_receipt_path=HERE/'R06_control_frames_audit_receipt.json'
if control_frames_receipt_path.exists():
    receipt=json.loads(control_frames_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_control_frames_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==14
    assert len(report['dependency_source_sha256'])==310 and len(report['cached_dependency_olean_sha256'])==308
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['word_ir_control_frame_assembly_proved'] and receipt['arbitrary_scratch_initialization_proved']
    assert receipt['computed_frame_consumed_by_bank_clients_proved'] and receipt['all_five_initialized_current_bank_clients_proved']
    assert receipt['selected_frame_bound']==75 and receipt['selected_hashed_frame_bound']==87
    assert receipt['literal_client_predicate_and_programs_printed']
    assert all(name in report['executed_program_definitions'] for name in ['WordHashFramedBank.Clients','WordHashControlFrames.assemble','WordHashFramedBank.hashed'])
    assert not receipt['full_framed_erase_and_controller_composition_proved'] and not receipt['full_input_output_movement_charge_proved']
    assert not receipt['simultaneous_physical_peak_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
framed_backend_receipt_path=HERE/'R06_framed_backend_audit_receipt.json'
if framed_backend_receipt_path.exists():
    receipt=json.loads(framed_backend_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_framed_backend_migration_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==25
    assert len(report['dependency_source_sha256'])==314 and len(report['cached_dependency_olean_sha256'])==310
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_counter_store_charge']==8 and receipt['framed_erase_selected_extra_per_site']==144
    assert receipt['caller_selected_extra_per_site']==152 and receipt['complete_framed_erase_proved']
    assert receipt['executable_backend_law_derived'] and receipt['actual_dual_transfer_batch_both_schedules_proved']
    assert receipt['concrete_initialized_active_epoch_schedules_proved']
    assert all(name in report['executed_program_definitions'] for name in ['WordHashBankBackend.Program','WordHashBankBackend.Law','WordHashBackendControl.Schedules'])
    review=json.loads((HERE/'R06_framed_backend_review.json').read_text(encoding='utf-8'))
    assert 14<=review['compiler_commands_used']<=16 and review['compiler_commands_maximum']==16
    assert review['component_exit_verified'] and not review['full_round_gate_passed']
    assert [c['number'] for c in review['commands']]==list(range(1,review['compiler_commands_used']+1))
    assert not receipt['full_framed_controller_and_history_composition_proved'] and not receipt['full_input_output_movement_charge_proved']
    assert not receipt['simultaneous_physical_peak_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['whole_paper_verified'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
core_history_receipt_path=HERE/'R06_core_history_audit_receipt.json'
if core_history_receipt_path.exists():
    receipt=json.loads(core_history_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_framed_core_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==8
    assert len(report['dependency_source_sha256'])==316 and len(report['cached_dependency_olean_sha256'])==314
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    assert '8810' in report['statements'][receipt['roots'][-1]]['statement']
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_framed_core_finish_step_run_proved'] and receipt['prepared_successor_metadata_derived']
    assert receipt['exact_state_fixed_acceptance_transfers_sites_refinement_proved']
    assert receipt['selected_core_extra_per_site']==152 and receipt['selected_extra_over_prior_measured_per_site']==140
    assert receipt['selected_history_coefficient']==8810 and receipt['hash_sites_per_input_bound']==40
    assert receipt['selected_initialized_history_bound_proved'] and receipt['reference_bank_charge_still_present']
    assert all(name in report['executed_program_definitions'] for name in ['WordHashFramedCore.core','WordHashFramedHistory.finish','WordHashFramedHistory.fixedStep','WordHashFramedHistory.run'])
    review=json.loads((HERE/'R06_core_history_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==4 and review['compiler_commands_maximum']==8 and review['prior_commands_used']==16
    assert review['component_exit_verified'] and review['required_operational_composition_endpoint_proved']
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['full_template_materialization_and_movement_proved'] and not receipt['flat_word_only_whole_update_proved']
    assert not receipt['simultaneous_physical_peak_proved'] and not receipt['actual_epoch_conditional_distribution_proved']
    assert not receipt['expected_whole_update_time'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
actual_raw_receipt_path=HERE/'R07_actual_raw_audit_receipt.json'
if actual_raw_receipt_path.exists():
    receipt=json.loads(actual_raw_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_raw_product_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==26
    assert len(report['dependency_source_sha256'])==318 and len(report['cached_dependency_olean_sha256'])==316
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['finite_independent_raw_product_law_proved'] and receipt['actual_candidate_step_run_work_factorization_proved']
    assert receipt['fixed_raw_prefix_sampler_pushforward_proved'] and receipt['actual_residual_bank_charge_pushforward_proved']
    assert receipt['normalized_mean_equivalence_proved'] and receipt['initialized_selected_product_domination_proved']
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    assert all(name in report['executed_program_definitions'] for name in ['FiniteRawProduct.total','WordHashActualRawLaw.experiment','WordHashActualRawLaw.bankCharge','WordHashActualRawLaw.selectedWork'])
    review=json.loads((HERE/'R07_actual_raw_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==10 and review['original_compiler_commands_maximum']==8 and review['compiler_commands_maximum']==10
    assert review['explicit_two_command_syntax_review']['at_command']==8 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,11))
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['actual_epoch_bank_means_proved']
    assert not receipt['linear_expected_bank_charge_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['full_primitive_movement_accounting_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
epoch_coordinates_receipt_path=HERE/'R07_epoch_coordinates_audit_receipt.json'
if epoch_coordinates_receipt_path.exists():
    receipt=json.loads(epoch_coordinates_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_epoch_coordinates_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==23
    assert len(report['dependency_source_sha256'])==320 and len(report['cached_dependency_olean_sha256'])==318
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_initialized_call_skeleton_proved'] and receipt['actual_represented_coupled_contexts_proved']
    assert receipt['actual_bank_charge_entry_projection_proved'] and receipt['actual_epoch_raw_coordinate_binding_proved']
    assert receipt['seed_independent_call_epoch_key_capacity_operation_proved'] and receipt['matched_hash_exponent_equality_proved']
    assert receipt['epoch_coordinate_in_range_proved'] and receipt['actual_call_count_per_input_bound']==10
    assert receipt['finite_product_coordinate_fubini_proved']
    assert all(name in report['executed_program_definitions'] for name in ['WordHashActualCallSkeleton.requests','WordHashActualCallSkeleton.entries','WordHashActualEpochCoordinates.Coordinates'])
    review=json.loads((HERE/'R07_epoch_coordinates_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==7 and review['compiler_commands_maximum']==8 and review['component_exit_verified']
    assert review['remaining_three_command_scope_review']['at_command']==5
    assert [c['number'] for c in review['commands']]==list(range(1,8))
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['actual_per_call_mean_instantiation_proved'] and not receipt['linear_expected_bank_charge_proved']
    assert not receipt['expected_whole_update_time'] and not receipt['full_primitive_movement_accounting_proved']
    assert not receipt['simultaneous_physical_peak_proved'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']
actual_bank_mean_receipt_path=HERE/'R07_actual_bank_mean_audit_receipt.json'
if actual_bank_mean_receipt_path.exists():
    receipt=json.loads(actual_bank_mean_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_bank_mean_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==3 and len(report['statements'])==len(report['axioms'])==40
    assert len(report['dependency_source_sha256'])==323 and len(report['cached_dependency_olean_sha256'])==320
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['actual_call_address_safety_proved'] and receipt['actual_represented_reference_records_proved']
    assert receipt['actual_per_call_mean_instantiation_proved'] and receipt['actual_epoch_bank_means_proved']
    assert receipt['linear_expected_bank_charge_proved'] and receipt['initialized_selected_product_mean_proved']
    assert receipt['bank_mean_coefficient']==3279360 and receipt['selected_mean_coefficient']==3288170
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    assert all(name in report['executed_program_definitions'] for name in ['WordHashActualCallFamily.calls','WordHashActualBankMean.workAt','WordHashActualRawLaw.bankCharge','WordHashActualRawLaw.selectedWork'])
    review=json.loads((HERE/'R07_actual_bank_mean_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==11 and review['compiler_commands_maximum']==12 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,12))
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['actual_epoch_conditional_distribution_proved'] and not receipt['expected_whole_update_time']
    assert not receipt['full_primitive_movement_accounting_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

frame_movement_receipt_path=HERE/'R06_frame_movement_audit_receipt.json'
if frame_movement_receipt_path.exists():
    receipt=json.loads(frame_movement_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_executed_snapshot_erase_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==2 and len(report['statements'])==len(report['axioms'])==23
    assert len(report['dependency_source_sha256'])==315 and len(report['cached_dependency_olean_sha256'])==313
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['frame_snapshot_executed'] and receipt['actual_erase_uses_executed_snapshot']
    assert receipt['actual_erase_legacy_behavior_and_work_comparison']
    assert (receipt['snapshot_same_run_work'],receipt['refresh_same_run_work'])==(61,68)
    assert receipt['snapshot_erase_program_law_charge']==204 and receipt['additional_erase_work_per_hash_site']==60
    assert all(name in report['executed_program_definitions'] for name in ['WordHashFrameReadProgram.execute','WordHashFrameReadProgram.refresh','WordHashSnapshotErase.erase','WordHashSnapshotErase.program'])
    review=json.loads((HERE/'R06_frame_movement_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==4 and review['compiler_commands_maximum']==8 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,5))
    assert review['source_based_endpoint_adjustment_after_command_1']['no_compiler_counter_reset']
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['snapshot_backend_selected_by_verified_core_history'] and not receipt['new_initialized_mean_proved']
    assert not receipt['complete_template_materialization_proved'] and not receipt['full_primitive_movement_accounting_proved']
    assert not receipt['expected_whole_update_time'] and not receipt['simultaneous_physical_peak_proved']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

snapshot_composition_receipt_path=HERE/'R06_snapshot_composition_audit_receipt.json'
if snapshot_composition_receipt_path.exists():
    receipt=json.loads(snapshot_composition_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_snapshot_composition_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==24
    assert len(report['dependency_source_sha256'])==329 and len(report['cached_dependency_olean_sha256'])==325
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['snapshot_backend_selected_by_verified_core_history'] and receipt['actual_prepared_state_and_recursive_refinement_proved']
    assert receipt['initialized_experiment_available_proved'] and receipt['initialized_snapshot_selected_mean_proved']
    assert receipt['wrapper_site_coefficient']==272 and receipt['core_measured_extra_site_coefficient']==260
    assert receipt['initialized_selected_overhead_coefficient']==13610 and receipt['bank_mean_coefficient']==3279360
    assert receipt['selected_mean_coefficient']==3292970
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    assert all(name in report['executed_program_definitions'] for name in ['WordHashSnapshotControl.put','WordHashSnapshotControl.erase','WordHashSnapshotCore.core','WordHashSnapshotHistory.run','WordHashSnapshotExpectation.experiment'])
    review=json.loads((HERE/'R06_snapshot_composition_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==2 and review['compiler_commands_maximum']==12 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==[1,2]
    for item in review['source_variant_pins'].values():
        assert sha(HERE/'R06_sources'/(item['original']+'.lean'))==item['original_sha256']
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['complete_template_materialization_proved'] and not receipt['full_primitive_movement_accounting_proved']
    assert not receipt['expected_whole_update_time'] and not receipt['simultaneous_physical_peak_proved']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

resident_frame_receipt_path=HERE/'R06_resident_frame_audit_receipt.json'
if resident_frame_receipt_path.exists():
    receipt=json.loads(resident_frame_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_resident_frame_preparation_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==3 and len(report['statements'])==len(report['axioms'])==26
    assert len(report['dependency_source_sha256'])==315 and len(report['cached_dependency_olean_sha256'])==312
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['resident_word_register_ir_proved'] and receipt['executed_resident_initialization_proved']
    assert receipt['executed_resident_normalization_proved'] and receipt['executed_resident_lifecycle_updates_proved']
    assert receipt['actual_resident_preparation_all_branch_refinement_proved'] and receipt['actual_target_and_reservation_instantiation_proved']
    assert receipt['real_initialization_to_resident_preparation_proved']
    assert (receipt['initialization_word_work'],receipt['normalization_word_work_bound'])==(46,34)
    assert receipt['entered_normalization_word_work_bound']==57 and receipt['metadata_counter_word_work']==5
    assert receipt['preparation_work_bound']==400 and receipt['initialized_preparation_work_bound']==447
    assert all(name in report['executed_program_definitions'] for name in ['WordHashResidentIR.run','WordHashResidentLifecycle.initializeCode','WordHashResidentLifecycle.normalizeCode','WordHashResidentPreparation.prepare','WordHashResidentPreparation.initializePrepare'])
    assert 'WordHashFlatControl.encode' not in report['executed_program_definitions']
    assert 'WordHashArenaMode.State' not in report['executed_program_definitions']
    review=json.loads((HERE/'R06_resident_frame_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==11 and review['compiler_commands_maximum']==12 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,12))
    assert review['prior_focused_attempts_preserved']==3
    assert not review['full_round_gate_passed'] and not receipt['whole_paper_verified']
    assert not receipt['resident_preparation_selected_by_whole_history'] and not receipt['complete_template_materialization_proved']
    assert not receipt['full_primitive_movement_accounting_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['expected_whole_update_time'] and not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

resident_wiring_receipt_path=HERE/'R06_resident_wiring_audit_receipt.json'
if resident_wiring_receipt_path.exists():
    receipt=json.loads(resident_wiring_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_resident_initialized_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==26
    assert len(report['dependency_source_sha256'])==335 and len(report['cached_dependency_olean_sha256'])==331
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(name in report['statements'] for name in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    assert receipt['word_only_candidate_projection_proved'] and receipt['actual_resident_core_output_refinement_proved']
    assert receipt['actual_resident_step_preparation_and_born_seed_installation_proved'] and receipt['resident_preparation_selected_by_whole_history']
    assert receipt['actual_recursive_resident_frame_heap_refinement_proved'] and receipt['actual_initial_word_seed_and_register_setup_proved']
    assert receipt['runtime_semantic_encode_and_function_request_eliminated'] and receipt['initialized_resident_selected_mean_proved']
    assert receipt['core_extra_selected_work_bound']==80 and receipt['step_extra_selected_work_bound']==1024
    assert receipt['initial_word_setup_work']==61 and receipt['initialized_selected_additive_constant']==62
    assert receipt['initialized_selected_overhead_coefficient']==14634 and receipt['bank_mean_coefficient']==3279360
    assert receipt['selected_mean_coefficient']==3293994
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    assert all(name in report['executed_program_definitions'] for name in ['WordHashResidentProducer.candidate','WordHashResidentCore.execute','WordHashResidentStep.execute','WordHashResidentHistory.initializeWords','WordHashResidentHistory.run','WordHashResidentHistory.start'])
    assert all(name not in report['executed_program_definitions'] for name in ['WordHashFlatControl.encode','WordHashArenaMode.State','WordHashWordPreparation.Request'])
    review=json.loads((HERE/'R06_resident_wiring_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==11 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,12))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not receipt['complete_template_materialization_proved'] and not receipt['control_memory_view_and_full_ABI_lowering_proved']
    assert not receipt['full_primitive_movement_accounting_proved'] and not receipt['simultaneous_physical_peak_proved']
    assert not receipt['expected_whole_update_time'] and not receipt['whole_paper_verified']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

abi_entry_receipt_path=HERE/'R06_abi_entry_audit_receipt.json'
if abi_entry_receipt_path.exists():
    receipt=json.loads(abi_entry_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_callee_entry_abi_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==4 and len(report['statements'])==len(report['axioms'])==30
    assert len(report['dependency_source_sha256'])==319 and len(report['cached_dependency_olean_sha256'])==315
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['common_word_register_machine_proved','executed_callee_entry_transfers_proved','direct_control_field_staging_proved','actual_bank_and_complete_erase_instantiated','direct_resident_counter_refresh_proved','concrete_backend_program_law_proved']:
        assert receipt[key]
    assert receipt['setup_charge_bound']==98 and receipt['hashed_setup_charge_bound']==110
    assert receipt['counter_refresh_charge']==5 and receipt['backend_charge_per_hash_site']==192
    for key in ['caller_ports_save_restore_and_returns_proved','abi_backend_selected_by_whole_history','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_abi_entry_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==5 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,6))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

abi_history_receipt_path=HERE/'R06_abi_history_audit_receipt.json'
if abi_history_receipt_path.exists():
    receipt=json.loads(abi_history_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_abi_initialized_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==6 and len(report['statements'])==len(report['axioms'])==40
    assert len(report['dependency_source_sha256'])==338 and len(report['cached_dependency_olean_sha256'])==332
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['actual_abi_control_and_migration_schedules_proved','abi_backend_selected_by_whole_history','actual_resident_step_and_recursive_history_proved','actual_initial_word_setup_proved','runtime_semantic_encode_and_function_request_eliminated','actual_initialized_selected_bank_domination_proved','actual_initialized_selected_product_mean_proved']:
        assert receipt[key]
    assert receipt['control_charge_per_hash_site']==197 and receipt['semantic_extra_per_hash_site']==185
    assert receipt['semantic_selected_overhead_coefficient']==10610 and receipt['initialized_selected_overhead_coefficient']==11634
    assert receipt['initialized_selected_additive_constant']==62 and receipt['bank_mean_coefficient']==3279360
    assert receipt['selected_mean_coefficient']==3290994
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    for key in ['caller_ports_save_restore_and_returns_proved','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_abi_history_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==1 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==[1]
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

erasure_receipt_path=HERE/'R06_erasure_audit_receipt.json'
if erasure_receipt_path.exists():
    receipt=json.loads(erasure_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_counter_free_bank_erase_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt','runtime_source_audit']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==8 and len(report['statements'])==len(report['axioms'])==30
    assert len(report['dependency_source_sha256'])==327 and len(report['cached_dependency_olean_sha256'])==319
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    source_audit=json.loads((ROOT/receipt['runtime_source_audit']).read_text(encoding='utf-8'))
    assert len(source_audit['definitions_and_structures'])==32 and source_audit['source_sha256']==receipt['source_sha256']
    assert report['runtime_instrumented_calls_absent'] and report['runtime_call_audit_forbidden_patterns']
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['counter_free_instruction_interpreters_proved','word_fuel_preserved_by_loop_erasure','recursive_lookup_and_unlink_erasure_proved','all_actual_bank_clients_counter_free','complete_actual_compacting_erase_counter_free','unconditional_data_projection_proved','elaborated_runtime_call_audit_passed']:
        assert receipt[key]
    for key in ['caller_ports_save_restore_and_returns_proved','erasure_selected_by_whole_resident_history','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_erasure_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==8 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,9))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

erased_history_receipt_path=HERE/'R06_erased_history_audit_receipt.json'
if erased_history_receipt_path.exists():
    receipt=json.loads(erased_history_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_counter_free_initialized_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt','runtime_source_audit']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==6 and len(report['statements'])==len(report['axioms'])==26
    assert len(report['dependency_source_sha256'])==352 and len(report['cached_dependency_olean_sha256'])==346
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    source_audit=json.loads((ROOT/receipt['runtime_source_audit']).read_text(encoding='utf-8'))
    assert len(source_audit['definitions_and_structures'])==31 and source_audit['source_sha256']==receipt['source_sha256']
    assert report['runtime_instrumented_calls_absent'] and report['runtime_call_audit_forbidden_patterns']
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['counter_free_control_and_migration_schedules_proved','counter_free_preparation_and_seed_producer_proved','counter_free_core_and_prepared_step_proved','counter_free_recursive_initialized_history_proved','word_fuel_preserved','unconditional_step_accepted_and_data_projection_proved','unconditional_history_frame_heap_projection_proved','erasure_selected_by_whole_resident_history','source_and_elaborated_runtime_call_audit_passed','proof_adapters_absent_from_runtime_calls']:
        assert receipt[key]
    assert receipt['separate_annotated_selected_mean_coefficient']==3290994 and receipt['separate_annotated_selected_additive_constant']==62
    for key in ['caller_ports_save_restore_and_returns_proved','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_erased_history_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==7 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,8))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

caller_receipt_path=HERE/'R06_caller_audit_receipt.json'
if caller_receipt_path.exists():
    receipt=json.loads(caller_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_caller_transport_history_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt','runtime_source_audit']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==8 and len(report['statements'])==len(report['axioms'])==53
    assert len(report['dependency_source_sha256'])==360 and len(report['cached_dependency_olean_sha256'])==352
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    source_audit=json.loads((ROOT/receipt['runtime_source_audit']).read_text(encoding='utf-8'))
    assert len(source_audit['definitions_and_structures'])==65 and source_audit['source_sha256']==receipt['source_sha256']
    assert len(report['runtime_definition_selection'])==54 and len(report['separate_interpretations_and_proof_adapters'])==7
    assert report['runtime_instrumented_calls_absent'] and report['runtime_call_audit_forbidden_patterns']
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['actual_finite_register_caller_ir_proved','pure_and_charged_caller_ir_equivalence_proved','source_to_input_moves_selected_by_bank_assembly','preparation_failure_restore_selected_by_initialized_history','successful_callee_result_transfer_selected','caller_scratch_packet_preserved','unconditional_caller_history_data_refinement_proved','source_and_elaborated_runtime_call_audit_passed']:
        assert receipt[key]
    for key,value in [('argument_move_charge_bound',13),('extended_assembly_charge_bound',112),('save_charge_bound',76),('restore_charge_bound',76),('commit_charge_bound',78),('normalization_charge_bound',48),('initial_result_transfer_charge_bound',46),('step_transport_charge_bound',202),('history_transport_charge_coefficient',202)]:
        assert receipt[key]==value
    for key in ['incoming_source_and_callee_output_interface_materialization_proved','all_interior_argument_context_result_moves_proved','all_bank_port_moves_globally_counted','new_caller_history_complete_selected_mean_proved','caller_ports_save_restore_and_returns_proved','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_caller_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==5 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,6))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

port_history_receipt_path=HERE/'R06_port_history_audit_receipt.json'
if port_history_receipt_path.exists():
    receipt=json.loads(port_history_receipt_path.read_text(encoding='utf-8'))
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_incremental_actual_setup_trace_extended_mean_source_types_axioms_fresh_kernel'
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['incremental_new_source_build'] and not report['fresh_whole_project_source_build']
    assert len(report['modules'])==6 and len(report['statements'])==len(report['axioms'])==41
    assert len(report['dependency_source_sha256'])==366 and len(report['cached_dependency_olean_sha256'])==360
    assert all(set(ax)<={'propext','Classical.choice','Quot.sound'} for ax in report['axioms'].values())
    assert all(n in report['statements'] for n in receipt['roots'])
    assert report['annotation_only'] and not report['runtime_sources_changed']
    assert receipt['runtime_entry']==report['runtime_entry']=='DynamicLexBFS.WordHashCallerHistory.start'
    for module,digest in receipt['source_sha256'].items():
        assert sha(HERE/'R06_sources'/f'{module}.lean')==digest==report['source_sha256'][module]
    for key in ['actual_setup_argument_trace_proved','setup_surcharge_derived_from_executed_ir','complete_erase_trace_bound_proved','recursive_migration_trace_bound_proved','unconditional_caller_history_data_erasure_proved','initialization_invariants_instantiate_hash_site_bound','caller_setup_port_moves_globally_counted','extended_selected_work_includes_setup_and_transport','extended_selected_product_mean_proved']:
        assert receipt[key]
    for key,value in [('surcharge_per_setup',14),('setup_trace_per_hash_site_bound',2),('initialized_hash_site_coefficient',40),('initialized_setup_trace_coefficient',80),('setup_surcharge_coefficient',1120),('caller_transport_coefficient',202),('initial_transport_constant',46),('extended_selected_additive_constant',108),('extended_selected_overhead_coefficient',12956),('actual_bank_mean_coefficient',3279360),('extended_selected_mean_coefficient',3292316)]:
        assert receipt[key]==value
    assert receipt['external_edit_model']=='Fixed external edit list independent of sampled raw words; no seed-observing external adversary'
    for key in ['incoming_source_and_callee_output_interface_materialization_proved','all_interior_argument_context_result_moves_proved','all_port_and_kernel_boundary_moves_globally_counted','full_primitive_movement_accounting_proved','simultaneous_physical_peak_proved','expected_whole_update_time','whole_paper_verified']:
        assert not receipt[key]
    review=json.loads((HERE/'R06_port_history_review.json').read_text(encoding='utf-8'))
    assert review['compiler_commands_used']==9 and review['compiler_commands_maximum']==16 and review['component_exit_verified']
    assert [c['number'] for c in review['commands']]==list(range(1,10))
    assert review['prior_focused_attempts_preserved']==3 and not review['full_round_gate_passed']
    assert not lookup['RAM:resize']['complete'] and not lookup['RAM:hash_family']['complete']

for r in rounds.values():
    assert all(dep in rounds and int(dep[1:])<int(r['id'][1:]) for dep in r['depends_on'])
    assert r['focused_attempt_allowance']==3
    assert 0<=r['focused_attempts_used']<=3 or r.get('explicit_replan_receipt')
    assert r['acceptance_gate'] and r['expected_artifacts']
    if r['gate_passed']:
        assert r['gate_evidence'] and all(rounds[d]['gate_passed'] for d in r['depends_on'])
        for item in r['gate_evidence']:
            assert (ROOT/item['path']).exists() and sha(ROOT/item['path'])==item['sha256']
        for cid in r['claim_ids']:
            assert lookup[cid]['complete'] or lookup[cid]['kind'] in ['conjecture','external_claims','open_question','future_work','empirical','release'],cid
if (HERE/'R18_runtime_install_receipt.json').exists():
    receipt=read('R18_runtime_install_receipt.json')
    assert receipt['status']=='installed_verified_fresh_timing_tables_and_reviewed_numerical_prose'
    for key in ['previous_campaign','server_results','analysis_receipt','facts','visual_review']:
        assert sha(ROOT/receipt[key])==receipt[key+'_sha256']
    assert receipt['completed_worker_records']==442 and receipt['raw_files']==443
    assert receipt['family_runs']==120 and receipt['configurations']==12
    assert receipt['server_driver_failed_after_all_timing_workers_completed']
    assert not receipt['matched_before_after_runtime_improvement_claim']
    assert not receipt['raw_timings_altered_or_reused_from_old_campaign']
    for name,digest in receipt['timing_source_sha256'].items():assert sha(ROOT/name)==digest
    current_data=json.loads((ROOT/'bfs/paper_data5.json').read_text())
    assert current_data['meta']['source_sha256']==receipt['timing_source_sha256']
    analysis=json.loads((ROOT/receipt['analysis_receipt']).read_text())
    assert sha(ROOT/'bfs/paper_data5.json')==analysis['data_sha256']
    assert sha(ROOT/'bfs/workload_analysis.json')==analysis['workload_sha256']
    assert receipt['all_five_table_sha256']==analysis['table_sha256']
    for name,digest in receipt['all_five_table_sha256'].items():assert sha(ROOT/'bfs_paper'/name)==digest
    if (HERE/'R18_dictionary_space_install_receipt.json').exists():
        qualification=read('R18_dictionary_space_install_receipt.json')
        assert qualification['status']=='installed_reviewed_live_RAM_vs_retained_Python_allocation_qualification'
        assert qualification['previous_manuscript_sha256']==receipt['current_manuscript_sha256']
        assert qualification['manuscript_sha256']==sha(ROOT/'bfs_paper/dynlexbfs.tex')
        assert qualification['unchanged_timing_source_sha256']==receipt['timing_source_sha256']
        assert qualification['unchanged_all_five_table_sha256']==receipt['all_five_table_sha256']
        for key in ['review_archive','before_manuscript','visual_review','tree_probe','actual_updater_probe']:
            assert sha(ROOT/qualification[key])==qualification[key+'_sha256']
        assert sha(ROOT/qualification['before_manuscript'])==receipt['current_manuscript_sha256']
        assert not qualification['runtime_regeneration_required'] and not qualification['code_changed']
        assert not qualification['mathematical_result_statements_changed']
        assert qualification['new_Lean_proof_credit']==0 and not qualification['full_R11_gate']
        assert not qualification['whole_paper_verified'] and not qualification['whole_pdf_visual_review_complete']
        import zipfile
        build=read('R18_dictionary_space_manuscript_build.json')
        assert build['status']=='clean_build_rendered_pending_visual_review' and build['underfull_warning_count']==0
        assert build['source_sha256']==qualification['manuscript_sha256']
        assert build['pdf_sha256']==qualification['pdf_sha256'] and build['pages']==31
        restored=tex
        for old,new in reversed(build['changes']):
            assert restored.count(new)==1
            restored=restored.replace(new,old)
        assert restored==private_input(ROOT/qualification['before_manuscript']).read_text(encoding='utf-8')
        with zipfile.ZipFile(ROOT/qualification['review_archive']) as z:
            assert z.testzip() is None
            assert hashlib.sha256(z.read('dynlexbfs.tex')).hexdigest()==qualification['manuscript_sha256']
            assert hashlib.sha256(z.read('dynlexbfs.pdf')).hexdigest()==qualification['pdf_sha256']
            for name,digest in receipt['all_five_table_sha256'].items():
                assert hashlib.sha256(z.read(name)).hexdigest()==digest
        visual=json.loads((ROOT/qualification['visual_review']).read_text())
        assert visual['directly_reviewed_current_pages']==build['changed_or_new_page_numbers']==[14,15,28,29,30]
        assert visual['all_changed_pages_reviewed'] and not visual['observed_clipping_or_overlap']
        assert visual['pdf_sha256']==qualification['pdf_sha256']
        for probe_key,memory_name in [('tree_probe','R11_python_child_dictionary_capacity_01_memory.json'),
                                      ('actual_updater_probe','R11_lexbfs_dictionary_capacity_01_memory.json')]:
            probe=json.loads((ROOT/qualification[probe_key]).read_text())
            assert not probe['whole_paper_verified'] and probe['new_Lean_proof_credit']==0
            for name,digest in probe['source_sha256'].items():assert sha(ROOT/name)==digest
            memory=read(memory_name)
            assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
            assert memory['peak_job_committed_bytes']<=memory['commit_limit_bytes']<=1250000000
        assert not lookup['LEX:complexity:certificate_space']['complete']
        assert not lookup['LEX:complexity:all_state_space']['complete'] and not lookup['RAM:peak']['complete']
    else:
        assert sha(ROOT/'bfs_paper/dynlexbfs.tex')==receipt['current_manuscript_sha256']
    if (HERE/'R15_R16_mixed_probe_01.json').exists():
        mixed=read('R15_R16_mixed_probe_01.json')
        assert mixed['status']=='passed_bounded_random_mixed_histories'
        assert (mixed['histories'],mixed['vertices'],mixed['updates'])==(200,5,8000)
        assert not mixed['universal_correctness_proved'] and not mixed['whole_paper_verified']
        for name,digest in mixed['source_sha256'].items():assert sha(ROOT/name)==digest
        memory=read('R15_R16_mixed_probe_01_memory.json')
        assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
        assert memory['peak_job_committed_bytes']<=memory['commit_limit_bytes']<=1250000000
        assert not lookup['BFS:12']['complete'] and not lookup['BFS:revised:level_access']['complete']
    assert not receipt['whole_paper_verified'] and not receipt['final_whole_source_CI_public_artifact_referee_or_submission_gates_closed']
    assert not receipt['all_correctness_campaign_source_receipts_reconciled']
    import zipfile
    for key in ['previous_campaign','server_results']:
        with zipfile.ZipFile(ROOT/receipt[key]) as archive:assert archive.testzip() is None
    with zipfile.ZipFile(ROOT/receipt['server_results']) as archive:
        manifest=json.loads(archive.read('results_manifest.json'))
        raw={n:h for n,h in manifest.items() if n.startswith('bfs/raw/') and n.endswith('.json.gz')}
        assert len(raw)==443
        for name,digest in raw.items():assert sha(ROOT/name)==digest
    if (HERE/'R18_table_portability_check.json').exists():
        portable=read('R18_table_portability_check.json')
        assert portable['status']=='passed_actual_verifier_line_ending_portability_and_wrong_number_rejection'
        assert portable['verifier_sha256']==sha(ROOT/'bfs/verify_paper_data.py')
        assert portable['lf_tables_with_native_windows_emitter_pass'] and portable['changed_numeric_cell_rejected']
        assert not portable['full_Linux_CI_run']

if (HERE/'R15_guard_audit_receipt.json').exists():
    receipt=read('R15_guard_audit_receipt.json')
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    spec=read('R15_guard_audit_spec.json')
    for kind in ['report','source_archive','memory_receipt','source_correspondence']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert receipt['status']=='passed_fresh_insertion_guard_source_types_axioms_kernel'
    assert report['status']=='passed' and report['fresh_dependency_closure_source_build']
    assert report['modules']==spec['modules'] and len(report['modules'])==16
    assert report['source_sha256']==spec['source_sha256']==receipt['source_sha256']
    assert len(report['statements'])==len(report['axioms'])==receipt['new_declarations']==4
    assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in report['axioms'].values())
    assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3'
    assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh']
    assert report['kernel_replay']['includes_imports'] and report['warnings_as_errors']
    assert not report['fresh_whole_project_source_build'] and not report['whole_paper_verified']
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert memory['raw_exit_code']==0 and memory['shared_memory_budget_mutex_held']
    assert memory['hard_limits_verified_before_every_process_continuation']
    assert 0<memory['peak_job_committed_bytes']<=memory['commit_limit_bytes']<=1250000000
    assert memory['per_process_hard_working_set_bytes']<=350000000
    assert not receipt['actual_stored_map_domain_instantiation_proved']
    assert not receipt['formal_Python_interpreter_or_heap_refinement'] and not receipt['repair_loop_correctness_proved']
    assert not receipt['cost_or_RAM_bound_proved']
    assert receipt['concluding_types']==report['statements']
    main=report['statements']['DynamicLexBFS.ArxivBFSInsertionGuard.no_missing']
    assert '(valid : ValidView E r order parent level)' in main
    assert '(levels : ∀ v, state.level v=if v∈order then some (level v) else none)' in main
    assert '(indices : ∀ v∈order, ∃ i, state.index v=some i)' in main
    corr=json.loads((ROOT/receipt['source_correspondence']).read_text(encoding='utf-8'))
    assert corr['status']=='passed_literal_prefix_AST_and_version_difference_checks'
    assert corr['current_source_sha256']==sha(ROOT/'bfs/bfs_inc.py')
    assert corr['model_source_sha256']==receipt['source_sha256']['ArxivBFSInsertionGuard']
    assert lookup['BFS:revised:level_access']['status']=='checked_component' and not lookup['BFS:revised:level_access']['complete']
    assert rounds['R15']['focused_attempts_used']==(3 if (HERE/'R15_unchanged_audit_receipt.json').exists() else (2 if (HERE/'R15_inert_audit_receipt.json').exists() else 1))
    assert not rounds['R15']['gate_passed']
    import zipfile
    with zipfile.ZipFile(ROOT/receipt['source_archive']) as archive:
        assert archive.testzip() is None
        for module,digest in spec['source_sha256'].items():
            assert hashlib.sha256(archive.read(module+'.lean')).hexdigest()==digest
            assert sha(ROOT/spec['source_origins'][module])==digest

if (HERE/'R15_stored_projection_progress.json').exists():
    progress=read('R15_stored_projection_progress.json')
    assert ledger['shared_BFS_projection_candidate']==progress
    assert progress['same_existing_initializer_and_arbitrary_mixed_runner'] and progress['no_future_valid_view_assumption']
    assert progress['original_backend_law_and_empty_initial_world_hypotheses_retained']
    assert sum(entry['statements'] for entry in progress['sources'].values())==14
    for module,entry in progress['sources'].items():
        assert sha(ROOT/entry['path'])==entry['sha256']
        compiled=read(entry['compiler_report'])
        assert sha(HERE/entry['compiler_report'])==entry['compiler_report_sha256']
        assert compiled['status']=='compiled_candidate_not_accepted' and compiled['exit_code']==0 and compiled['log']==''
        assert compiled['source_sha256']==entry['sha256']
    assert sha(ROOT/progress['source_audit_spec'])==progress['source_audit_spec_sha256']
    assert sha(ROOT/progress['source_archive'])==progress['source_archive_sha256']
    spec=json.loads((ROOT/progress['source_audit_spec']).read_text(encoding='utf-8'))
    assert len(spec['modules'])==progress['fresh_component_source_modules']==1112 and spec['expected_statements']==14
    import zipfile
    with zipfile.ZipFile(ROOT/progress['source_archive']) as archive:
        assert archive.testzip() is None
        for module,digest in spec['source_sha256'].items():assert hashlib.sha256(archive.read('source/'+module+'.lean')).hexdigest()==digest
    assert not progress['fresh_component_audit_launched'] and not progress['fresh_component_kernel_passed']
    assert not progress['concrete_bounded_bank_and_all_call_safety_instantiation_proved']
    assert not progress['legacy_routine_equivalence_proved'] and not progress['constant_time_inverse_numbering_query_proved']
    assert not progress['original_law_expected_time_or_total_RAM_proved']
    assert progress['new_accepted_proof_credit']==0 and not progress['registered_inventory_updated'] and not progress['whole_paper_verified']
    assert not rounds['R15']['gate_passed'] and not rounds['R16']['gate_passed']

if (HERE/'R15_unchanged_progress.json').exists():
    progress=read('R15_unchanged_progress.json')
    source=ROOT/progress['source']
    assert sha(source)==progress['source_sha256']
    assert len(progress['declarations'])==12 and progress['compiler_attempts']==[1,2,3]
    assert progress['all_failed_compiler_sources_and_logs_preserved'] and progress['proof_only_repairs']
    compiled=read(progress['local_compiler_report'])
    assert sha(HERE/progress['local_compiler_report'])==progress['local_compiler_report_sha256']
    assert compiled['status']=='compiled_candidate_not_accepted' and compiled['exit_code']==0
    assert compiled['source_sha256']==progress['source_sha256'] and compiled['log']==''
    assert '4.35.0-rc3' in compiled['lean_version'] and '470d5ce1400764999581fd26d5d72b00d990b0f4' in compiled['lean_version']
    observation=json.loads((ROOT/progress['server_observation']).read_text(encoding='utf-8'))
    assert sha(ROOT/progress['server_observation'])==progress['server_observation_sha256']
    assert observation['audit_sha256']==progress['server_audit_sha256']
    assert observation['stage']==observation['audit_status']==observation['kernel_status']=='passed'
    assert observation['compiled_modules']==19 and observation['statements']==12 and observation['allowed_axioms_only']
    assert observation['kernel_fresh'] and observation['kernel_includes_imports']
    assert observation['fresh_dependency_closure_source_build']
    assert observation['observation_only'] and not observation['full_audit_sources_logs_and_result_archive_retrieved']
    assert 0<observation['peak_cgroup_memory_bytes']<=8000000000
    launch=read('R15_unchanged_remote_01_launch.json')
    assert sha(HERE/'run_r15_unchanged_remote_01.py')==launch['driver_sha256']==observation['driver_sha256']
    assert launch['source_sha256']['ArxivBFSUnchangedInsertion']==sha(source)
    for n in [1,2,3]:
        folder=HERE/f'R15_unchanged_compiler_evidence/attempt_{n:02d}'
        attempt=json.loads((folder/'attempt.json').read_text(encoding='utf-8'))
        assert sha(folder/source.name)==attempt['source_sha256']
        assert (folder/'compile.log').read_text(encoding='utf-8')==attempt['log']
    assert lookup['BFS:11']['unchanged_guard_candidate']==progress and not lookup['BFS:11']['complete']
    accepted=(HERE/'R15_unchanged_audit_receipt.json').exists()
    assert progress['full_audit_archive_retrieved']==accepted and progress['independent_local_receipt_validation_passed']==accepted
    assert progress['new_accepted_proof_credit']==(12 if accepted else 0) and not progress['whole_paper_verified']
    assert not progress['actual_initialized_map_invariants_instantiated'] and not progress['repair_loops_proved']
    assert not progress['cost_or_total_RAM_proved'] and not progress['fresh_whole_project_audit']
    assert not progress['whole_R15_complete'] and not rounds['R15']['gate_passed']

if (HERE/'R15_unchanged_audit_receipt.json').exists():
    receipt=read('R15_unchanged_audit_receipt.json')
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    assert receipt['status']=='passed_fresh_ordinary_unchanged_insertion_source_types_axioms_kernel'
    for key in ['report','source_archive','memory_receipt','predecessor_receipt','retrieval']:
        assert sha(ROOT/receipt[key])==receipt[key+'_sha256']
    assert report['status']=='passed' and report['fresh_dependency_closure_source_build'] and report['warnings_as_errors']
    assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3' and '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
    assert receipt['new_declarations']==len(report['statements'])==len(report['axioms'])==12
    assert receipt['fresh_dependency_modules']==len(report['modules'])==19
    assert receipt['source_sha256']==report['source_sha256']==read('R15_unchanged_audit_spec.json')['source_sha256']
    assert receipt['concluding_types']==report['statements']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh'] and report['kernel_replay']['includes_imports']
    assert report['driver_sha256']==sha(HERE/'run_r15_unchanged_remote_01.py')
    assert not report['kernel_replay']['independent_kernel_implementation'] and not report['whole_paper_verified']
    for name,used in report['axioms'].items():assert name in report['literal_types'] and set(used)<={'propext','Classical.choice','Quot.sound'}
    budget=json.loads((ROOT/receipt['memory_receipt']).read_text(encoding='utf-8'))
    assert budget['process_tree_quotas_verified'] and budget['swap_max_bytes']==0
    assert 0<report['peak_cgroup_memory_bytes']<=budget['memory_max_bytes']<=8000000000
    assert sum(budget['research_unit_limits'].values())<=8000000000
    import zipfile
    with zipfile.ZipFile(ROOT/receipt['source_archive']) as archive:
        assert archive.testzip() is None
        for module,digest in receipt['source_sha256'].items():
            assert hashlib.sha256(archive.read(module+'.lean')).hexdigest()==digest
    assert not receipt['actual_initialized_map_invariants_instantiated'] and not receipt['formal_Python_or_heap_refinement']
    assert not receipt['repair_loop_correctness_proved'] and not receipt['expected_time_or_total_RAM_proved']
    assert not receipt['global_inventory_registration_updated'] and not receipt['whole_paper_verified']
    assert rounds['R15']['focused_attempts_used']==3 and not rounds['R15']['gate_passed']

if (HERE/'R15_inert_audit_receipt.json').exists():
    receipt=read('R15_inert_audit_receipt.json')
    assert receipt['status']=='passed_fresh_ordinary_unreachable_tail_insertion_source_types_axioms_kernel'
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    spec=read('R15_inert_audit_spec.json')
    for kind in ['report','source_archive','memory_receipt','guard_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert report['status']=='passed' and report['fresh_dependency_closure_source_build']
    assert report['toolchain']==receipt['toolchain']=='leanprover/lean4:v4.35.0-rc3'
    assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh']
    assert report['kernel_replay']['includes_imports'] and not report['kernel_replay']['independent_kernel_implementation']
    assert report['warnings_as_errors'] and report['driver_sha256']==sha(HERE/'run_r15_inert_remote_01.py')
    assert receipt['new_declarations']==len(report['statements'])==len(report['axioms'])==7
    assert receipt['fresh_dependency_modules']==len(report['modules'])==18
    assert report['source_sha256']==spec['source_sha256']==receipt['source_sha256']
    assert receipt['concluding_types']==report['statements']
    for name,used in report['axioms'].items():
        assert set(used)<={'propext','Classical.choice','Quot.sound'}
        assert '@'+name in report['literal_types'] or name in report['literal_types']
    for module,digest in spec['source_sha256'].items():assert sha(ROOT/spec['source_origins'][module])==digest
    for module,digest in read('R15_guard_audit_receipt.json')['source_sha256'].items():
        assert receipt['source_sha256'][module]==digest
    statement=report['statements']['DynamicLexBFS.ArxivBFSUnreachableInsertion.first_return_correct']
    assert '(valid : ValidView E r order parent level)' in statement
    assert '(earliest : parent=ParentState.first E r order)' in statement
    assert '(levels : ∀ v, state.level v=if v∈order then some (level v) else none)' in statement
    assert '(tailMissing : state.level x=none)' in statement
    assert 'ValidView (Dynamic.update true E x y) r order parent level' in statement
    assert receipt['old_valid_view_and_old_earliest_parent_hypotheses_explicit']
    for key in ['actual_stored_map_domain_instantiation_proved','nonimproving_reachable_tail_guard_branch_proved',
                'formal_Python_interpreter_or_heap_refinement','repair_loop_correctness_proved','cost_or_RAM_bound_proved',
                'fresh_whole_project_source_build','whole_paper_verified']:
        assert not receipt[key]
    memory=json.loads((ROOT/receipt['memory_receipt']).read_text())
    assert memory==report['budget'] and memory['process_tree_quotas_verified']
    assert 0<memory['memory_max_bytes']<=8000000000 and memory['swap_max_bytes']==0
    assert sum(memory['research_unit_limits'].values())<=8000000000
    assert 0<report['peak_cgroup_memory_bytes']<=memory['memory_max_bytes']
    assert receipt['local_timeout_preserved_with_zero_acceptance_credit']
    assert sha(ROOT/receipt['local_failure'])==receipt['local_failure_sha256']
    assert read('R15_inert_local_failure.json')['new_accepted_proof_credit']==0
    assert lookup['BFS:11']['status']=='checked_component' and not lookup['BFS:11']['complete']
    assert rounds['R15']['focused_attempts_used']==(3 if (HERE/'R15_unchanged_audit_receipt.json').exists() else 2) and not rounds['R15']['gate_passed']
    import zipfile
    with zipfile.ZipFile(ROOT/receipt['source_archive']) as archive:
        assert archive.testzip() is None
        for module,digest in spec['source_sha256'].items():
            assert hashlib.sha256(archive.read(module+'.lean')).hexdigest()==digest
if (HERE/'R16_nontree_audit_receipt.json').exists():
    receipt=read('R16_nontree_audit_receipt.json')
    report=json.loads((ROOT/receipt['report']).read_text(encoding='utf-8'))
    spec=read('R16_nontree_audit_spec.json')
    for kind in ['report','source_archive','memory_receipt']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert receipt['status']=='passed_fresh_nontree_deletion_source_types_axioms_kernel'
    assert report['status']=='passed' and report['fresh_dependency_closure_source_build']
    assert report['modules']==spec['modules'] and len(report['modules'])==17
    assert report['source_sha256']==spec['source_sha256']==receipt['source_sha256']
    assert len(report['statements'])==len(report['axioms'])==receipt['new_declarations']==13
    assert all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in report['axioms'].values())
    assert report['toolchain']=='leanprover/lean4:v4.35.0-rc3'
    assert '470d5ce1400764999581fd26d5d72b00d990b0f4' in report['lean_version']
    assert report['warnings_as_errors'] and not report['whole_paper_verified']
    assert not report['fresh_whole_project_source_build']
    assert report['kernel_replay']['status']=='passed' and report['kernel_replay']['fresh']
    assert report['kernel_replay']['includes_imports'] and not report['kernel_replay']['independent_kernel_implementation']
    budget=report['budget']
    assert budget['process_tree_quotas_verified'] and budget['swap_max_bytes']==0
    assert 0<report['peak_cgroup_memory_bytes']<=budget['memory_max_bytes']<=8000000000
    assert sum(budget['research_unit_limits'].values())<=8000000000
    assert receipt['prestate_earliest_parent_invariant_required']
    assert not receipt['actual_initialization_and_repair_loop_invariant_instantiated']
    main=receipt['concluding_declaration']
    assert report['statements'][main]==receipt['concluding_type']
    assert '(earliest : parent=ParentState.first E r order)' in receipt['concluding_type']
    assert '(valid : ValidView E r order parent level)' in receipt['concluding_type']
    assert '(nontree : parent y≠some x)' in receipt['concluding_type']
    assert lookup['BFS:12']['nontree_component_receipt']=='bfs/formal/completion_2026-10-11/R16_nontree_audit_receipt.json'
    assert lookup['BFS:12']['status']=='checked_component' and not lookup['BFS:12']['complete']
    assert rounds['R16']['focused_attempts_used']==1 and not rounds['R16']['gate_passed']
    import zipfile
    with zipfile.ZipFile(ROOT/receipt['source_archive']) as archive:
        assert archive.testzip() is None
        for module,digest in spec['source_sha256'].items():
            assert hashlib.sha256(archive.read(module+'.lean')).hexdigest()==digest
            assert sha(ROOT/spec['source_origins'][module])==digest

if (HERE/'R11_frontend_card_review_638_643.json').exists():
    review=read('R11_frontend_card_review_638_643.json')
    old_card=read('R11_native_preparation_history_RAM_review_638.json')
    successor=read('R11_native_frontend_history_RAM_review_644.json')
    assert review['new_accepted_checks']==78 and review['accepted_attempt']==641
    assert review['accepted_checks']==3383 and review['full_deliverables_closed']==0
    assert old_card['bounded_card_review_performed'] and old_card['status']=='reviewed_incomplete'
    assert old_card['deliverables']==successor['deliverables']==review['original_six_deliverables']
    assert len(successor['deliverables'])==6 and successor['attempt_range']==[644,649]
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    assert review['frontend_preflight_only_passed_statements']==51
    assert len(review['frontend_preflight_only_passed_modules'])==13
    assert [row['attempt'] for row in review['attempts']]==list(range(638,644))
    for row in review['attempts']:
        assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed']

if (HERE/'R11_frontend_card_review_644_649.json').exists():
    review=read('R11_frontend_card_review_644_649.json')
    old_card=read('R11_native_frontend_history_RAM_review_644.json')
    successor=read('R11_native_step_history_RAM_review_650.json')
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert old_card['status']=='reviewed_incomplete' and old_card['bounded_card_review_performed']
    assert old_card['attempts_launched']==list(range(644,650))
    assert review['original_six_deliverables']==old_card['deliverables']==successor['deliverables']
    assert successor['attempt_range']==[650,655] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(650,650+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for item in review['attempts']:assert sha(ROOT/item['evidence'])==item['sha256']
    assert not review['kernel_timeout_changed'] and not review['memory_limits_changed']

if (HERE/'R11_history_card_review_650_655.json').exists():
    review=read('R11_history_card_review_650_655.json')
    old=read('R11_native_step_history_RAM_review_650.json')
    successor=read('R11_native_continuation_history_RAM_review_656.json')
    assert old['status']=='reviewed_incomplete' and old['bounded_card_review_performed']
    assert old['attempts_launched']==list(range(650,656))
    assert review['original_six_deliverables']==old['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_passed_attempt']==651 and review['source_screen_passed_statements']==34
    assert successor['attempt_range']==[656,661] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(656,656+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert not rounds['R11']['gate_passed']

if (HERE/'R11_native_step_source_validation_651.json').exists():
    from validate_r11_step_source_evidence_651 import validate as validate_step_source
    assert validate_step_source(HERE)==read('R11_native_step_source_validation_651.json')
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_history_source_validation_659.json').exists():
    from validate_r11_native_history_source_659 import validate as validate_native_history_source
    checked=validate_native_history_source(HERE)
    assert checked==read('R11_native_history_source_validation_659.json')
    snapshot=read('CURRENT_NATIVE_HISTORY_SOURCE_659.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==48 and snapshot['source_modules']==13
    assert snapshot['native_history_from_sound_prestate_source_checked']
    assert not snapshot['actual_initialized_native_History_proved']
    assert not snapshot['selected_history_cost_transfer_proved'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_initialization_source_validation_661.json').exists():
    from validate_r11_native_initialization_source_661 import validate as validate_initialization_source
    checked=validate_initialization_source(HERE)
    assert checked==read('R11_native_initialization_source_validation_661.json')
    snapshot=read('CURRENT_NATIVE_INITIALIZATION_SOURCE_661.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==66 and snapshot['initialization_inner_statements']==18
    assert snapshot['actual_native_seed_salt_and_frame_initializer_source_checked']
    assert not snapshot['protected_initialization_composed'] and not snapshot['actual_initialized_native_History_proved']
    assert not snapshot['selected_history_cost_transfer_proved'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    review=read('R11_history_initialization_card_review_656_661.json')
    previous=read('R11_native_continuation_history_RAM_review_656.json')
    successor=read('R11_native_initialized_history_RAM_review_662.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(656,662))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert successor['attempt_range']==[662,667] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(662,662+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_full_initialization_source_validation_663.json').exists():
    from validate_r11_native_full_initialization_source_663 import validate as validate_full_initializer_source
    checked=validate_full_initializer_source(HERE)
    assert checked==read('R11_native_full_initialization_source_validation_663.json')
    snapshot=read('CURRENT_NATIVE_FULL_INITIALIZATION_SOURCE_663.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==78 and snapshot['source_modules']==21
    assert snapshot['actual_protected_initializer_and_returnOutput_source_checked']
    assert snapshot['physical_initial_target_matched_in_source_screen']
    assert not snapshot['actual_initialized_native_History_proved'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_actual_initialized_history_source_validation_664.json').exists():
    from validate_r11_actual_initialized_history_source_664 import validate as validate_actual_initialized_history
    checked=validate_actual_initialized_history(HERE)
    assert checked==read('R11_actual_initialized_history_source_validation_664.json')
    snapshot=read('CURRENT_ACTUAL_INITIALIZED_HISTORY_SOURCE_664.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==87 and snapshot['source_modules']==23
    assert snapshot['initial_Sound_derived_from_actual_initializer_source_checked']
    assert snapshot['actual_saved_prefix_SP_and_private_continuation_source_checked']
    assert snapshot['actual_initialized_native_history_source_checked'] and snapshot['original_edits_and_raw_draws_preserved']
    assert snapshot['targets']==['WordHashInteriorHistory.start','WordHashPhysicalHistory.start']
    assert not snapshot['cold_constructor_and_catalog_refinement_proved']
    assert not snapshot['selected_history_cost_transfer_proved'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_initialized_history_cost_card_review_662_667.json').exists():
    review=read('R11_initialized_history_cost_card_review_662_667.json')
    previous=read('R11_native_initialized_history_RAM_review_662.json')
    successor=read('R11_native_actual_charge_RAM_review_668.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(662,668))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['lookup_charge_candidate_compiled'] and not review['put_charge_candidate_compiled']
    assert review['latest_failing_module']=='WordHashCommonBackendPutPhysicalCharge'
    assert successor['attempt_range']==[668,673] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(668,668+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_physical_charge_source_validation_668.json').exists():
    from validate_r11_native_physical_charge_source_668 import validate as validate_physical_charge_source
    checked=validate_physical_charge_source(HERE)
    assert checked==read('R11_native_physical_charge_source_validation_668.json')
    snapshot=read('CURRENT_NATIVE_PUT_PHYSICAL_CHARGE_SOURCE_668.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==95 and snapshot['source_modules']==25
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['full_imported_kernel_passed']
    assert not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_incremental_owned_put_charge_validation_669.json').exists():
    from validate_r11_incremental_owned_put_charge import validate as validate_incremental_owned_put
    checked=validate_incremental_owned_put(HERE,669)
    assert checked==read('R11_incremental_owned_put_charge_validation_669.json')
    snapshot=read('CURRENT_INCREMENTAL_OWNED_PUT_CHARGE_669.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==98 and snapshot['candidate_modules']==26
    assert snapshot['fresh_source_modules']==1 and snapshot['fresh_statements']==3
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert snapshot['reused_predecessor_attempt']==668 and not snapshot['fresh_whole_source_audit']
    assert snapshot['actual_owned_put_preparation_hash_kernel_and_return_charge_source_checked']
    assert not snapshot['whole_Core_Step_or_History_charge_transfer_proved']
    assert not snapshot['original_law_expected_native_history_time_proved']
    assert not snapshot['total_RAM_proved'] and not snapshot['cold_constructor_and_catalog_refinement_proved']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['full_imported_kernel_passed']
    assert not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_incremental_control_put_charge_validation_671.json').exists():
    from validate_r11_incremental_control_put_charge import validate as validate_incremental_control_put
    checked=validate_incremental_control_put(HERE,671)
    assert checked==read('R11_incremental_control_put_charge_validation_671.json')
    snapshot=read('CURRENT_INCREMENTAL_CONTROL_SINGLE_PUT_CHARGE_671.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==106 and snapshot['candidate_modules']==28
    assert snapshot['fresh_source_modules']==3 and snapshot['fresh_statements']==11
    assert snapshot['new_source_modules']==2 and snapshot['new_statements']==8
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert snapshot['actual_control_put_refresh_and_single_put_guard_frame_charge_source_checked']
    assert snapshot['same_physical_Core_body_link_requires_explicit_inactive_tag_and_counter_equalities']
    assert not snapshot['whole_Core_Step_or_History_charge_transfer_proved']
    assert not snapshot['original_law_expected_native_history_time_proved']
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_card_review_668_673.json').exists():
    review=read('R11_native_charge_card_review_668_673.json')
    previous=read('R11_native_actual_charge_RAM_review_668.json')
    successor=read('R11_native_erase_history_RAM_review_674.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(668,674))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==87 and review['source_screen_exit_statements']==106
    assert review['new_source_screened_statements']==19
    assert review['additional_unlink_visits_module_compiled_without_complete_metadata_screen']
    assert review['latest_failing_module']=='WordHashCommonBackendOwnedUnlinkPhysicalCharge'
    assert successor['attempt_range']==[674,679] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(674,674+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_incremental_unlink_charge_validation_674.json').exists():
    from validate_r11_incremental_unlink_charge import validate as validate_incremental_unlink
    checked=validate_incremental_unlink(HERE,674)
    assert checked==read('R11_incremental_unlink_charge_validation_674.json')
    snapshot=read('CURRENT_INCREMENTAL_ACTUAL_UNLINK_CHARGE_674.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==112 and snapshot['candidate_modules']==30
    assert snapshot['fresh_source_modules']==5 and snapshot['fresh_statements']==17
    assert snapshot['new_source_modules']==2 and snapshot['new_statements']==6
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert snapshot['actual_unlink_visits_derived_not_assumed']
    assert snapshot['actual_owned_unlink_preparation_hash_chain_return_counters_charge_source_checked']
    assert not snapshot['whole_Core_Step_or_History_charge_transfer_proved']
    assert not snapshot['original_law_expected_native_history_time_proved']
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

for validation_path in sorted(HERE.glob('R11_native_charge_extension_validation_*.json')):
    from validate_r11_native_charge_extension import validate as validate_native_charge_extension
    attempt=int(validation_path.stem.rsplit('_',1)[1])
    checked=validate_native_charge_extension(HERE,attempt)
    assert checked==read(validation_path.name)
    snapshot=read(f'CURRENT_NATIVE_CHARGE_EXTENSION_{attempt}.json')
    assert sha(HERE/snapshot['source_validation'])==snapshot['source_validation_sha256']
    assert snapshot['candidate_statements']==checked['total_metadata_statements']
    assert snapshot['fresh_statements']+snapshot['reused_statements']==snapshot['candidate_statements']
    assert snapshot['fresh_source_modules']+snapshot['reused_source_modules']==snapshot['candidate_modules']
    for cache_field in ['fresh_source_modules','fresh_statements','reused_source_modules','reused_statements','reused_predecessor_attempt']:
        assert snapshot[cache_field]==checked[cache_field]
    assert snapshot['accepted_backend_attempt']==641 and snapshot['accepted_backend_checks']==3383
    assert not snapshot['whole_Core_Step_or_History_charge_transfer_proved']
    assert not snapshot['original_law_expected_native_history_time_proved']
    assert not snapshot['total_RAM_proved'] and not snapshot['graph_expected_update_time_proved']
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_erase_card_review_674_679.json').exists():
    review=read('R11_erase_card_review_674_679.json')
    previous=read('R11_native_erase_history_RAM_review_674.json')
    successor=read('R11_native_erase_normalization_RAM_review_680.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(674,680))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==106
    assert review['source_screen_exit_statements']==139 and review['new_source_screened_statements']==33
    assert review['actual_search_charge_module_compiled'] and review['actual_inside_erase_charge_source_screen_passed']
    assert review['outer_frame_counter_normalization_cost_obligation_open']
    assert review['existing_frame_normalization_output_equalities_do_not_prove_cost']
    assert successor['attempt_range']==[680,685] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(680,680+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_erase_dual_card_review_680_685.json').exists():
    review=read('R11_erase_dual_card_review_680_685.json')
    previous=read('R11_native_erase_normalization_RAM_review_680.json')
    successor=read('R11_native_migration_history_RAM_review_686.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(680,686))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==139
    assert review['source_screen_exit_statements'] in [162,174]
    assert review['new_source_screened_statements']==review['source_screen_exit_statements']-139
    assert review['frame_counter_cost_normalization_source_checked']
    assert review['actual_full_control_and_single_erase_source_checked']
    assert review['actual_dual_and_erase_both_source_checked']==(review['source_screen_exit_statements']==174)
    assert not review['outer_frame_counter_normalization_cost_obligation_open']
    assert review['full_kernel_acceptance_pending'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[686,691] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(686,686+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_685.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_685.json')
    assert snapshot['candidate_statements']==174 and snapshot['candidate_modules']==42
    assert snapshot['fresh_source_modules']==17 and snapshot['fresh_statements']==79
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_native_charge_extension_validation_686.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_686.json')
    assert snapshot['candidate_statements']==174 and snapshot['candidate_modules']==42
    assert snapshot['fresh_source_modules']==17 and snapshot['fresh_statements']==79
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_native_charge_extension_validation_688.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_688.json')
    assert snapshot['candidate_statements']==180 and snapshot['candidate_modules']==43
    assert snapshot['fresh_source_modules']==18 and snapshot['fresh_statements']==85
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_migration_card_review_686_691.json').exists():
    review=read('R11_migration_card_review_686_691.json')
    previous=read('R11_native_migration_history_RAM_review_686.json')
    successor=read('R11_native_core_history_RAM_review_692.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(686,692))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==162 and review['source_screen_exit_statements']==199
    assert review['new_source_screened_statements']==37 and len(review['attempts'])==6
    assert review['full_kernel_acceptance_pending'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[692,697] and len(successor['deliverables'])==6
    assert successor['attempts_launched']==list(range(692,692+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_691.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_691.json')
    assert snapshot['candidate_statements']==199 and snapshot['candidate_modules']==47
    assert snapshot['fresh_source_modules']==22 and snapshot['fresh_statements']==104
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_native_charge_extension_validation_692.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_692.json')
    assert snapshot['candidate_statements']==204 and snapshot['candidate_modules']==48
    assert snapshot['fresh_source_modules']==23 and snapshot['fresh_statements']==109
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

for cost_round_path in sorted(HERE.glob('R11_NATIVE_COST_ROUND_PROGRESS_*.json')):
    cost_round_progress=read(cost_round_path.name)
    cost_round_handoff=read('PLANNING_HANDOFF.json')
    if ROOT/cost_round_handoff['itemized_native_cost_round_progress']==cost_round_path:
        assert cost_round_handoff['itemized_native_cost_round_progress_sha256']==sha(cost_round_path)
    else:assert cost_round_progress.get('immutable_round_snapshot')
    assert cost_round_progress['attempt_range'][1]-cost_round_progress['attempt_range'][0]==5
    assert len(cost_round_progress['endpoints'])==6
    assert cost_round_progress['accepted_backend_attempt']==641 and cost_round_progress['accepted_backend_checks']==3383
    assert cost_round_progress['new_accepted_proof_credit']==0 and cost_round_progress['full_deliverables_closed']==0
    assert not cost_round_progress['whole_paper_verified'] and not cost_round_progress['total_simultaneously_live_RAM_verified']
    assert not cost_round_progress['graph_suffix_expected_time_verified'] and not cost_round_progress['fresh_whole_source_imported_kernel_gate_closed']
    for stored_endpoint in cost_round_progress.get('finite_store_endpoints',[]):
        assert sha(ROOT/stored_endpoint['source'])==stored_endpoint['source_sha256']
        assert stored_endpoint['accepted_proof_credit']==0 and not stored_endpoint['fresh_whole_source_kernel_verified']
        stored_spec=read(f'R11_native_step_screen_{stored_endpoint["complete_development_screen"]}/spec.json')
        assert stored_spec['source_sha256'][stored_endpoint['module']]==stored_endpoint['source_sha256']
        assert stored_endpoint['theorem'] in stored_spec['theorem_names'][stored_endpoint['module']]
    for endpoint in cost_round_progress['endpoints']:
        if endpoint['complete_development_screen'] or not cost_round_progress.get('immutable_round_snapshot'):
            assert sha(ROOT/endpoint['source'])==endpoint['source_sha256']
        else:assert sha(ROOT/endpoint['historical_source_snapshot'])==endpoint['source_sha256']
        assert endpoint['accepted_proof_credit']==0 and not endpoint['fresh_whole_source_kernel_verified']
        if endpoint['complete_development_screen']:
            cost_round_spec=read(f'R11_native_step_screen_{endpoint["complete_development_screen"]}/spec.json')
            assert endpoint['source_sha256']==cost_round_spec['source_sha256'][endpoint['module']]
            assert endpoint['theorem'] in cost_round_spec['theorem_names'][endpoint['module']]

if (HERE/'R11_native_charge_extension_validation_694.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_694.json')
    assert snapshot['candidate_statements']==213 and snapshot['candidate_modules']==50
    assert snapshot['fresh_source_modules']==25 and snapshot['fresh_statements']==118
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_core_history_card_review_692_697.json').exists():
    review=read('R11_core_history_card_review_692_697.json')
    previous=read('R11_native_core_history_RAM_review_692.json')
    successor=read('R11_native_history_mean_RAM_review_698.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(692,698))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==199 and review['source_screen_exit_statements'] in [213,217]
    assert review['new_source_screened_statements']==review['source_screen_exit_statements']-199
    assert review['actual_native_Step_source_checked']==(review['source_screen_exit_statements']==217)
    assert not review['actual_initialized_History_charge_source_checked'] and not review['original_law_mean_source_checked']
    assert review['full_kernel_acceptance_pending'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[698,703] and len(successor['deliverables'])==6
    assert successor['source_screen_entry_statements']==review['source_screen_exit_statements']
    assert successor['attempts_launched']==list(range(698,698+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_history_mean_card_review_698_703.json').exists():
    review=read('R11_history_mean_card_review_698_703.json')
    previous=read('R11_native_history_mean_RAM_review_698.json')
    successor=read('R11_native_finite_storage_RAM_review_704.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(698,704))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==217 and review['source_screen_exit_statements']==223
    assert review['new_source_screened_statements']==6
    assert review['actual_initialized_History_selected_charge_source_checked']
    assert review['original_fixed_edit_raw_law_selected_mean_source_checked']
    assert not review['finite_CPU_directory_layout_source_checked']
    assert review['separate_49_word_directory_layout_not_adopted_in_pipeline']
    assert (ROOT/review['concrete_storage_reconciliation']).is_file()
    assert review['full_kernel_acceptance_pending'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[704,709] and len(successor['deliverables'])==6
    assert successor['source_screen_entry_statements']==223
    assert successor['attempts_launched']==list(range(704,704+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_697.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_697.json')
    assert snapshot['candidate_statements']==217 and snapshot['candidate_modules']==51
    assert snapshot['fresh_source_modules']==26 and snapshot['fresh_statements']==122
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_native_charge_extension_validation_701.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_701.json')
    assert snapshot['candidate_statements']==223 and snapshot['candidate_modules']==53
    assert snapshot['fresh_source_modules']==28 and snapshot['fresh_statements']==128
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']

if (HERE/'R11_native_charge_extension_validation_683.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_683.json')
    assert snapshot['candidate_statements']==162 and snapshot['candidate_modules']==40
    assert snapshot['fresh_source_modules']==15 and snapshot['fresh_statements']==67
    assert snapshot['reused_source_modules']==25 and snapshot['reused_statements']==95
    current=read('PLANNING_HANDOFF.json');card=read(Path(current['active_proof_card']).name)
    assert current['frame_counter_cost_normalization_source_checked']
    assert current['frame_counter_cost_normalization_status']=='source_checked_full_kernel_acceptance_pending'
    assert not current['outer_frame_counter_normalization_cost_obligation_open']
    assert current['native_full_control_erase_charge_source_checked'] and current['native_single_erase_charge_source_checked']
    assert card['native_full_control_erase_charge_source_checked'] and card['native_single_erase_charge_source_checked']
    assert not snapshot['whole_Core_Step_or_History_charge_transfer_proved']
    assert not snapshot['original_law_expected_native_history_time_proved'] and not snapshot['total_RAM_proved']
    assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R14_replay_audit_receipt.json').exists():
    from validate_r14_replay_evidence import validate as validate_replay_evidence
    replay=validate_replay_evidence(HERE)
    receipt=read('R14_replay_audit_receipt.json')
    assert receipt['status']=='passed_fresh_exact_replay_source_types_axioms_imported_kernel'
    for kind in ['report','source_archive','results_archive','definition_review','manuscript']:
        assert sha(ROOT/receipt[kind])==receipt[kind+'_sha256']
    assert receipt['new_declarations']==12 and receipt['fresh_dependency_modules']==15
    assert receipt['arbitrary_finite_V_with_unreachable_residue'] and receipt['actual_recorded_final_stop_proved']
    assert not receipt['whole_paper_verified'] and not receipt['efficient_update_cost_or_RAM_proved']
    assert lookup['LEX:thm:replay']['complete'] and lookup['LEX:thm:replay']['status']=='proved_semantic_statement'
    assert lookup['LEX:thm:replay']['closure_evidence'][0]['concluding_type']==receipt['concluding_type']
    assert receipt['concluding_declaration'] in replay['axioms']
    refresh=read('R14_replay_ledger_refresh/review.json')
    assert sha(ROOT/refresh['previous_type_targets'])==refresh['old_type_targets_sha256']
    semantic_refresh_path=HERE/'R14_semantic_ledger_refresh/review.json'
    replay_target_path=(ROOT/read('R14_semantic_ledger_refresh/review.json')['previous_type_targets']
        if semantic_refresh_path.exists() else HERE/'claim_type_targets.json')
    assert sha(replay_target_path)==refresh['new_type_targets_sha256']
    old_targets=json.loads((ROOT/refresh['previous_type_targets']).read_text(encoding='utf-8-sig'))
    current_targets=json.loads(replay_target_path.read_text(encoding='utf-8-sig'))
    assert len(old_targets)==len(current_targets)==111
    assert [a['claim_id'] for a,b in zip(old_targets,current_targets) if a!=b]==['LEX:thm:replay']
    assert refresh['unchanged_type_target_rows']==110 and refresh['claim_rows_preserved']==112
    assert not refresh['proof_requirements_weakened']

if (HERE/'R14_existing_semantics_audit_receipt.json').exists():
    from validate_r14_existing_semantics import validate as validate_existing_semantics
    checked=validate_existing_semantics(HERE)
    receipt=read('R14_existing_semantics_audit_receipt.json')
    for key,value in checked.items():assert receipt[key]==value,key
    for key in ['definition_review','manuscript']:assert sha(ROOT/receipt[key])==receipt[key+'_sha256']
    refresh=read('R14_semantic_ledger_refresh/review.json')
    assert sha(ROOT/refresh['previous_type_targets'])==refresh['old_type_targets_sha256']
    assert sha(HERE/'claim_type_targets.json')==refresh['new_type_targets_sha256']
    assert sha(ROOT/refresh['previous_refresh_review'])==refresh['previous_refresh_review_sha256']
    old=json.loads((ROOT/refresh['previous_type_targets']).read_text(encoding='utf-8-sig'))
    current=read('claim_type_targets.json')
    assert len(old)==len(current)==111 and len(ledger['claims'])==112
    changed=[a['claim_id'] for a,b in zip(old,current) if a!=b]
    assert changed==refresh['changed_claims'] and set(changed)==set(checked['claims'])
    assert refresh['unchanged_type_target_rows']==108 and not refresh['proof_requirements_weakened']
    assert receipt['new_declarations']==0 and not receipt['new_verification_run'] and not receipt['whole_paper_verified']
    for claim,details in checked['claims'].items():
        row=lookup[claim];assert row['complete'] and row['status']=='proved_semantic_statement'
        assert row['closure_evidence'][0]['concluding_type']==details['concluding_type']

if (HERE/'R11_native_charge_extension_validation_705.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_705.json')
    assert snapshot['candidate_statements']==247 and snapshot['candidate_modules']==54
    assert snapshot['fresh_source_modules']==1 and snapshot['fresh_statements']==24
    assert snapshot['reused_source_modules']==53 and snapshot['reused_statements']==223
    assert snapshot['reused_predecessor_attempt']==701
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_706.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_706.json')
    assert snapshot['candidate_statements']==259 and snapshot['candidate_modules']==55
    assert snapshot['fresh_source_modules']==1 and snapshot['fresh_statements']==12
    assert snapshot['reused_source_modules']==54 and snapshot['reused_statements']==247
    assert snapshot['reused_predecessor_attempt']==705
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_709.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_709.json')
    assert snapshot['candidate_statements']==298 and snapshot['candidate_modules']==58
    assert snapshot['fresh_source_modules']==3 and snapshot['fresh_statements']==39
    assert snapshot['reused_source_modules']==55 and snapshot['reused_statements']==259
    assert snapshot['reused_predecessor_attempt']==706
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_cpu_card_review_704_709.json').exists():
    review=read('R11_cpu_card_review_704_709.json')
    previous=read('R11_native_finite_storage_RAM_review_704.json')
    successor=read('R11_native_controller_translation_RAM_review_710.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(704,710))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==223 and review['source_screen_exit_statements']==298
    assert review['new_source_screened_statements']==75 and review['uniform_CPU_compiler_source_checked']
    assert review['compiler_general_memory_operations_require_address_safety']
    assert review['actual_owned_copies_safety_discharged'] and not review['all_native_controller_translation_completed']
    assert review['full_kernel_acceptance_pending'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[710,715] and len(successor['deliverables'])==6
    assert successor['source_screen_entry_statements']==298
    assert successor['attempts_launched']==list(range(710,710+len(successor['attempts_launched'])))
    assert not successor['whole_paper_verified'] and not successor['original_full_target_achieved']
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_native_charge_extension_validation_711.json').exists():
    snapshot=read('CURRENT_NATIVE_CHARGE_EXTENSION_711.json')
    assert snapshot['candidate_statements']==314 and snapshot['candidate_modules']==60
    assert snapshot['fresh_source_modules']==2 and snapshot['fresh_statements']==16
    assert snapshot['reused_source_modules']==58 and snapshot['reused_statements']==298
    assert snapshot['reused_predecessor_attempt']==709
    assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

for attempt,statements,modules,new_statements,previous,old_statements,old_modules in [
    (713,353,62,39,711,314,60),(715,363,64,10,713,353,62),(718,372,66,9,715,363,64),
    (721,390,69,18,718,372,66),(723,401,71,11,721,390,69),(727,421,73,20,723,401,71),
    (731,436,76,15,727,421,73)]:
    if (HERE/f'R11_native_charge_extension_validation_{attempt}.json').exists():
        snapshot=read(f'CURRENT_NATIVE_CHARGE_EXTENSION_{attempt}.json')
        assert snapshot['candidate_statements']==statements and snapshot['candidate_modules']==modules
        assert snapshot['fresh_source_modules']==modules-old_modules and snapshot['fresh_statements']==new_statements
        assert snapshot['reused_source_modules']==old_modules and snapshot['reused_statements']==old_statements
        assert snapshot['reused_predecessor_attempt']==previous
        assert snapshot['new_accepted_proof_credit']==0 and not snapshot['whole_paper_verified']
        assert not snapshot['fresh_whole_source_audit'] and not snapshot['full_imported_kernel_passed']
        assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_actual_card_review_710_715.json').exists():
    review=read('R11_actual_card_review_710_715.json')
    previous=read('R11_native_controller_translation_RAM_review_710.json')
    successor=read('R11_native_callback_continuation_RAM_review_716.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(710,716))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['new_accepted_checks']==0 and review['full_deliverables_closed']==0
    assert review['source_screen_entry_statements']==298 and review['source_screen_exit_statements']==363
    assert review['new_source_screened_statements']==65
    assert review['actual_primitive_and_metadata_translations_source_checked']
    assert review['actual_28_restore_27_commit_source_checked'] and review['actual_staged_native_callback_source_checked']
    assert not review['callback_continuation_invariant_source_checked']
    assert not review['all_native_controller_translation_completed'] and not review['general_real_program_memory_safety_discharged']
    assert not review['total_RAM_proved'] and review['full_kernel_acceptance_pending']
    assert not review['original_full_target_achieved'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[716,721] and successor['source_screen_entry_statements']==363
    assert successor['attempts_launched']==list(range(716,716+len(successor['attempts_launched'])))
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_backend_card_review_716_721.json').exists():
    review=read('R11_backend_card_review_716_721.json')
    previous=read('R11_native_callback_continuation_RAM_review_716.json')
    successor=read('R11_native_backend_composition_RAM_review_722.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(716,722))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['source_screen_entry_statements']==363 and review['source_screen_exit_statements']==390
    assert review['new_source_screened_statements']==27 and review['new_accepted_checks']==0
    assert review['callback_continuation_source_checked'] and review['actual_backend_leaf_bindings_source_checked']
    assert review['actual_stored_word_shifts_source_checked'] and review['target_compiler_all_backend_constructors_present']
    assert not review['whole_interleaved_backend_equivalence_proved'] and not review['total_RAM_proved']
    assert not review['original_full_target_achieved'] and not review['whole_paper_verified']
    assert review['full_deliverables_closed']==0 and review['full_kernel_acceptance_pending']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed']
    assert successor['attempt_range']==[722,727] and successor['source_screen_entry_statements']==390
    assert successor['attempts_launched']==list(range(722,722+len(successor['attempts_launched'])))
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_setup_card_review_722_727.json').exists():
    review=read('R11_setup_card_review_722_727.json')
    previous=read('R11_native_backend_composition_RAM_review_722.json')
    successor=read('R11_native_pair_caller_composition_RAM_review_728.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['attempts_launched']==list(range(722,728))
    assert review['original_six_deliverables']==previous['deliverables']==successor['deliverables']
    assert review['source_screen_entry_statements']==390 and review['source_screen_exit_statements']==421
    assert review['new_source_screened_statements']==31 and review['new_accepted_checks']==0
    assert review['complete_actual_shift_suffixes_source_checked']
    assert review['actual_setup_source_and_write_address_safety_discharged']
    assert review['same_compiler_nonnative_composition_source_checked']
    assert not review['operand_pair_composed_source_checked'] and not review['full_shift_register_caller_source_checked']
    assert not review['whole_interleaved_native_controller_equivalence_proved'] and not review['total_RAM_proved']
    assert review['full_deliverables_closed']==0 and review['full_kernel_acceptance_pending']
    assert not review['original_full_target_achieved'] and not review['whole_paper_verified']
    assert not review['memory_limits_changed'] and not review['kernel_timeout_changed'] and review['strict_linter_unchanged']
    assert successor['attempt_range']==[728,733] and successor['source_screen_entry_statements']==421
    assert successor['attempts_launched']==list(range(728,728+len(successor['attempts_launched'])))
    for row in review['attempts']:assert sha(ROOT/row['evidence'])==row['sha256']
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

if (HERE/'R11_module_migration_733_full/validation.json').exists():
    from validate_r11_module_migration import validate as validate_module_migration
    migration=validate_module_migration(HERE)
    assert migration==read('R11_module_migration_733_full/validation.json')
    assert migration['dependency_modules']==831 and not migration['original_receipts_transferred']
    assert not migration['full_imported_kernel_invoked'] and not migration['whole_paper_verified']
    assert migration['new_accepted_proof_credit']==0
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

from validate_r11_public_component import validate as validate_public_component
for public_validation in HERE.glob('R11_public_component_*/validation.json'):
    number=int(public_validation.parent.name.removeprefix('R11_public_component_'))
    checked=validate_public_component(HERE,number)
    assert checked==read(public_validation.relative_to(HERE).as_posix())
    assert not checked['full_imported_kernel_invoked'] and checked['new_accepted_proof_credit']==0
    assert not checked['whole_paper_verified']
if (HERE/'CURRENT_PUBLIC_SOURCE.json').exists():
    current=read('CURRENT_PUBLIC_SOURCE.json')
    assert sha(ROOT/current['validation'])==current['validation_sha256']
    public_spec=read(f'R11_public_component_{current["attempt"]}/spec.json')
    assert current['modules']==public_spec['dependency_order']+public_spec['new_modules']
    assert current['source_sha256']==public_spec['source_sha256'] and current['theorem_names']==public_spec['theorem_names']
    assert current['named_statements']==public_spec['statement_count']
    assert not current['full_imported_kernel_invoked'] and not current['whole_paper_verified']
    active_progress=read(Path(read('PLANNING_HANDOFF.json')['itemized_native_cost_round_progress']).name)
    for row in active_progress.get('public_endpoints',[]):
        endpoint_spec=read(f'R11_public_component_{row["check"]}/spec.json')
        assert endpoint_spec['source_sha256'][row['module']]==row['source_sha256']
        assert row['theorem'] in endpoint_spec['theorem_names'][row['module']]
        assert row['accepted_proof_credit']==0
    assert not rounds['R11']['gate_passed'] and not lookup['LEX:thm:complexity']['complete']

public_review=HERE/'R11_public_card_review_740_745.json'
if public_review.exists():
    review=read(public_review.name)
    assert review['attempt_range']==[740,745] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==38
    assert not review['limits_changed'] and not review['whole_paper_verified'] and review['new_accepted_proof_credit']==0
    assert len(review['full_deliverables'])==6
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=json.loads((out/'observation.json').read_text(encoding='utf-8-sig'))
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    old_card=read('R11_public_controller_RAM_review_740.json')
    assert old_card['bounded_card_review_performed'] and old_card['review_sha256']==sha(public_review)
    assert old_card['status']=='reviewed_incomplete'
lookup_round_review=HERE/'R11_public_card_review_746_751.json'
if lookup_round_review.exists():
    review=read(lookup_round_review.name)
    assert review['attempt_range']==[746,751] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==13
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=json.loads((out/'observation.json').read_text(encoding='utf-8-sig'))
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    reviewed_card=read('R11_public_lookup_controller_RAM_review_746.json')
    assert reviewed_card['bounded_card_review_performed'] and reviewed_card['review_sha256']==sha(lookup_round_review)
    assert reviewed_card['status']=='reviewed_incomplete'
for progress_path in HERE.glob('R11_lookup_guard_progress_*.json'):
    progress=read(progress_path.name)
    assert progress['new_statements']==13 and not progress['actual_lookup_loop_composed']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    for validated in progress['validation']:
        assert sha(HERE/validated['path'])==validated['sha256']

physical_loop_card_review=HERE/'R11_public_card_review_752_757.json'
if physical_loop_card_review.exists():
    review=read(physical_loop_card_review.name)
    assert review['attempt_range']==[752,757] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==16
    assert review['physical_lookup_profile_checked'] and not review['finite_stored_lookup_controller_verified']
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=json.loads((out/'observation.json').read_text(encoding='utf-8-sig'))
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    reviewed_card=read('R11_public_lookup_loop_RAM_review_752.json')
    assert reviewed_card['bounded_card_review_performed'] and reviewed_card['review_sha256']==sha(physical_loop_card_review)
    assert reviewed_card['status']=='reviewed_incomplete'
for progress_path in HERE.glob('R11_lookup_loop_progress_*.json'):
    progress=read(progress_path.name)
    assert progress['new_statements']==16 and progress['physical_lookup_profile_composed']
    assert progress['RAM_fuel_strict_decrease_checked'] and progress['original_round_equation_and_uniqueness_checked']
    assert not progress['finite_stored_lookup_controller_verified'] and not progress['arbitrary_iteration_cutoff']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']

runtime_query_review=HERE/'R11_public_card_review_758_763.json'
if runtime_query_review.exists():
    review=read(runtime_query_review.name)
    assert review['attempt_range']==[758,763] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==43
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=json.loads((out/'observation.json').read_text(encoding='utf-8-sig'))
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    reviewed_card=read('R11_public_runtime_query_RAM_review_758.json')
    assert reviewed_card['bounded_card_review_performed'] and reviewed_card['review_sha256']==sha(runtime_query_review)
    assert reviewed_card['status']=='reviewed_incomplete'
if (HERE/'R11_mutation_wip_767.json').exists():
    from checkpoint_r11_mutation_wip_767 import validate as validate_mutation_wip_767
    validate_mutation_wip_767()
for progress_path in HERE.glob('R11_state_runtime_progress_*.json'):
    import hashlib as runtime_hashlib
    import zipfile as runtime_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==30 and progress['full_physical_state_erasure']
    assert progress['primitive_and_ROM_loops_erased'] and progress['cost_writer_erased_to_state_only_runtime']
    assert not progress['finite_stored_lookup_controller_verified'] and not progress['source_construction_and_simultaneous_RAM_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len([r for r in progress['evaluator_inventory'] if r['group']=='runtime_evaluator'])==18
    assert len([r for r in progress['evaluator_inventory'] if r['group']=='existing_state_only_leaf'])==7
    with runtime_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['evaluator_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert runtime_hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+re.escape(row['definition'])+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and runtime_hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharged\b|\bevents\b',declarations[0])

for progress_path in HERE.glob('R11_query_progress_*.json'):
    import hashlib as query_hashlib
    import zipfile as query_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==13 and progress['new_this_card']==43
    assert progress['state_only_preparation_and_query_composed'] and progress['intermediate_safety_and_Cache_derived']
    assert progress['original_fuel_and_preparation_programs'] and progress['actual_setup_callback_trajectory']
    assert not progress['finite_stored_controller_verified'] and not progress['source_construction_and_simultaneous_RAM_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==2
    with query_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert query_hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def run\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and query_hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

mutation_review=HERE/'R11_public_card_review_764_769.json'
if mutation_review.exists():
    review=read(mutation_review.name)
    assert review['attempt_range']==[764,769] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==17
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    assert [row['attempt'] for row in review['evidence']]==list(range(764,770))
    assert [row['status'] for row in review['evidence']]==['failed']*5+['complete']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    previous=read('R11_public_put_controller_RAM_review_764.json')
    successor=read('R11_public_put_branches_RAM_review_770.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['review_sha256']==sha(mutation_review)
    assert previous['deliverables']==successor['deliverables'] and successor['source_screen_entry_statements']==579
    assert not successor['whole_paper_verified'] and not successor['full_R06_gate'] and not successor['full_R11_gate']
for progress_path in HERE.glob('R11_mutation_progress_*.json'):
    import zipfile as mutation_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==17 and progress['original_stack_compiler_and_native_callbacks']
    assert progress['full_bank_CoreRep_Cache_continuations'] and progress['stored_core_results_derived']
    assert progress['intermediate_safety_and_readiness_derived'] and progress['frozen_original_runtime_definitions_and_theorem_headers_preserved']
    assert not progress['finite_stored_controller_verified'] and not progress['source_construction_and_simultaneous_RAM_verified']
    assert not progress['enclosing_Core_Step_initialized_History_verified'] and not progress['graph_expected_time_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==5
    with mutation_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

for progress_path in HERE.glob('R11_put_progress_*.json'):
    import zipfile as put_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==16 and progress['same_PairGuard_prepare_operands_and_comparison']
    assert progress['load_safety_and_intermediate_Cache_derived'] and progress['actual_missing_room_outcomes_derived']
    assert progress['concrete_branch_premises_fully_discharged'] and progress['original_three_put_branches_and_save_query_composed']
    assert progress['full_bank_CoreRep_Cache_continuations'] and progress['stored_core_results_derived']
    assert progress['guard_charge']==dict(backend_operations=14,translated_operations=112,comparison_prefix=4,comparison=1,total=117)
    assert not progress['enclosing_bank_incoming_payload_and_return_verified'] and not progress['required_enclosing_frame_input_metadata_observations_verified']
    assert not progress['finite_stored_controller_verified'] and not progress['source_construction_and_simultaneous_RAM_verified']
    assert not progress['enclosing_Core_Step_initialized_History_verified'] and not progress['graph_expected_time_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    assert [row['attempt'] for row in progress['exact_terminal_evidence']]==list(range(770,775))
    assert [row['status'] for row in progress['exact_terminal_evidence']]==['failed']*4+['complete']
    for row in progress['exact_terminal_evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==8
    with put_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

if (HERE/'R11_unlink_wip_782.json').exists():
    from checkpoint_r11_unlink_wip_782 import validate as validate_unlink_wip_782
    validate_unlink_wip_782()

if (HERE/'R11_resume_wip_807.json').exists():
    from checkpoint_r11_resume_wip_807 import validate as validate_resume_wip_807
    validate_resume_wip_807()

for progress_path in HERE.glob('R11_bank_unlink_progress_*.json'):
    import zipfile as bank_unlink_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==35 and progress['same_complete_PhysicalBank_unlink']
    assert progress['both_original_clear_call_sites_retained'] and progress['actual_RAM_depth_decrease_and_termination_derived']
    assert not progress['desired_result_cost_or_decrease_contract_assumed'] and not progress['whole_paper_verified']
    assert not progress['full_imported_kernel_invoked'] and progress['new_accepted_proof_credit']==0
    assert len(progress['runtime_inventory'])==12
    for row in progress['component_checks']:
        checked=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(checked/'sources.zip')==row['source_sha256']
        assert sha(checked/'results.zip')==row['results_sha256']
        assert sha(checked/'validation.json')==row['validation_sha256']
    with bank_unlink_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

for progress_path in HERE.glob('R11_erase_progress_*.json'):
    import zipfile as erase_zipfile
    progress=read(progress_path.name)
    assert not progress['whole_update_verified'] and not progress['whole_paper_verified']
    assert not progress['desired_output_cost_or_decrease_contract_assumed']
    assert progress['actual_lookup_RAM_fuel_decrease_instantiated']
    assert not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==progress['new_statements']
    assert progress['named_statements']==736+progress['new_statements']
    for component,row in progress['component_checks'].items():
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert read((out/'spec.json').relative_to(HERE).as_posix())['component']==component
        assert sha(out/'sources.zip')==row['source_sha256']
        assert sha(out/'results.zip')==row['results_sha256']
        assert sha(out/'validation.json')==row['validation_sha256']
    with erase_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bevents\b',definitions[0])

for progress_path in HERE.glob('R11_owned_unlink_progress_*.json'):
    import zipfile as owned_unlink_zipfile
    progress=read(progress_path.name)
    assert progress['previous_goal_turn']=='progress' and progress['complete_actual_owned_unlink']
    assert progress['bank_weak_frame_instantiated'] and progress['actual_materialized_incoming_RAM_constructed']
    assert progress['actual_RAM_zero_depth_and_return_counter_preservation'] and progress['both_banks_and_all_key_operands']
    assert not progress['runtime_selects_semantic_input_or_reference'] and not progress['future_desired_output_cost_preservation_contract']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==progress['new_statements']
    assert progress['named_statements']==809+progress['new_statements']
    for component,row in progress['component_checks'].items():
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert read((out/'spec.json').relative_to(HERE).as_posix())['component']==component
        assert sha(out/'sources.zip')==row['source_sha256']
        assert sha(out/'results.zip')==row['results_sha256']
        assert sha(out/'validation.json')==row['validation_sha256']
    with owned_unlink_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_erase_caller_progress_*.json'):
    import zipfile as erase_caller_zipfile
    progress=read(progress_path.name)
    assert progress['previous_goal_turn']=='progress'
    assert progress['complete_actual_inside_all_branches'] and progress['complete_actual_owned_erase']
    assert progress['complete_actual_control_erase'] and progress['complete_actual_sequential_both_bank_erase']
    assert progress['stored_core_and_head_live_RAM_outcomes'] and progress['actual_incoming_and_intermediate_Valid_constructed']
    assert progress['stored_frame_and_selected_counter_hash_distinct'] and progress['both_banks_and_all_key_operands']
    assert not progress['runtime_selects_semantic_input_or_reference'] and not progress['future_desired_output_cost_preservation_contract']
    assert progress['original_runtime_and_theorem_headers_preserved_after_freeze']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert progress['new_statements']==47 and progress['baseline_named_statements']==855
    assert progress['classification_additional_named_statements']==1
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==progress['new_statements']
    assert progress['named_statements']==progress['baseline_named_statements']+progress['new_statements']
    assert {c:r['new_statements'] for c,r in progress['component_checks'].items()}==dict(erase_inside=32,owned_erase=15)
    assert len(progress['itemized_progress'])==6
    assert len(set(module for row in progress['itemized_progress'] for module in row['modules']))==16
    for row in progress['itemized_progress']:
        spec=read(f'R11_public_component_{row["check"]}/spec.json')
        assert spec['component']==row['component'] and set(row['modules']).issubset(spec['new_modules'])
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    for component,row in progress['component_checks'].items():
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert read((out/'spec.json').relative_to(HERE).as_posix())['component']==component
        validation=read((out/'validation.json').relative_to(HERE).as_posix())
        assert validation['new_statements']==row['new_statements']
        assert sha(out/'sources.zip')==row['source_sha256']==validation['source_archive_sha256']
        assert sha(out/'results.zip')==row['results_sha256']==validation['results_archive_sha256']
        assert sha(out/'validation.json')==row['validation_sha256']
    with erase_caller_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_frame_finish_progress_*.json'):
    import zipfile as frame_finish_zipfile
    progress=read(progress_path.name)
    assert progress['previous_goal_turn']=='progress'
    assert progress['actual_29_current_register_reads_then_29_owned_copies'] and progress['captured_input_matches_actual_core_not_old_input']
    assert progress['all_three_original_frame_actions'] and progress['actual_dual_capture_normalize_capture_sequence']
    assert progress['complete_single_erase_and_acceptance'] and progress['direct_original_finishDual_and_finishErase_stored_core_and_frame']
    assert progress['actual_incoming_and_intermediate_Valid_constructed'] and progress['proposition_types_and_costs_preserved']
    assert not progress['runtime_selects_semantic_input_or_reference'] and not progress['future_desired_output_cost_preservation_contract']
    assert progress['new_statements']==20 and progress['baseline_named_statements']==902 and progress['named_statements']==922
    assert progress['named_modules']==193 and progress['closure_modules']==948
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==20 and len(progress['itemized_progress'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='frame_finish' and spec['new_statements']==20
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert progress['exact_parentheses_review']==spec['component_review']
    assert progress['selected_bounds']['copies']==232 and progress['selected_bounds']['capture']==1624
    assert len(progress['runtime_inventory'])==9
    with frame_finish_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_owned_put_progress_*.json'):
    import zipfile as owned_put_zipfile
    progress=read(progress_path.name)
    assert progress['previous_goal_turn']=='progress'
    assert progress['actual_guard_insert_overwrite_refusal_and_bank_return_frame'] and progress['original_bank_put_state_and_charge_equality']
    assert progress['all_29_selected_slots_and_original_payload_load_copy_executed'] and progress['actual_incoming_payload_and_intermediate_Valid_constructed']
    assert progress['complete_raw_recorded_raw_control_and_control_put'] and progress['returned_packet_true_answerTag_guard']
    assert progress['complete_single_insertion_saved_input_and_acceptance'] and progress['direct_original_finishPut_stored_core_and_frame']
    assert progress['original_runtime_and_theorem_headers_preserved_after_freeze']
    assert not progress['runtime_selects_semantic_input_or_reference'] and not progress['future_desired_output_cost_preservation_contract']
    assert progress['new_statements']==38 and progress['baseline_named_statements']==922 and progress['named_statements']==960
    assert progress['named_modules']==205 and progress['closure_modules']==960
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==38 and len(progress['itemized_progress'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='owned_put' and spec['new_statements']==38
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert progress['selected_bounds']['payload']==56 and progress['selected_bounds']['preparation']==1448
    assert progress['selected_bounds']['counter_result']==96 and progress['selected_bounds']['guard']==117
    assert len(progress['runtime_inventory'])==10
    with owned_put_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_dual_transfer_progress_*.json'):
    import zipfile as dual_transfer_zipfile
    progress=read(progress_path.name)
    assert progress['previous_goal_turn']=='progress'
    assert progress['actual_arbitrary_argument_field_and_current_record_capture'] and progress['complete_dual_acceptance_counter_record_and_old_bank_erase']
    assert progress['captured_dual_uses_actual_loaded_key_and_value'] and progress['original_29_slot_zero_key_load_setup_without_hash']
    assert progress['actual_cursor_recordLoad_and_refreshed_load_pipeline'] and progress['complete_missing_load_and_refusal_transfer_branches']
    assert progress['exact_PhysicalControl_dual_and_transfer_state_and_acceptance'] and progress['actual_observations_and_intermediate_Valid_constructed']
    assert progress['original_runtime_and_theorem_headers_preserved_after_freeze']
    assert not progress['runtime_selects_semantic_input_or_reference'] and not progress['future_desired_output_cost_preservation_contract']
    assert progress['new_statements']==28 and progress['baseline_named_statements']==960 and progress['named_statements']==988
    assert progress['named_modules']==217 and progress['closure_modules']==972
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and not progress['full_imported_kernel_invoked']
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==28 and len(progress['itemized_progress'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='dual_transfer' and spec['new_statements']==28
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert progress['selected_bounds']['argument_capture']==48 and progress['selected_bounds']['record_capture']==96
    assert len(progress['runtime_inventory'])==12
    with dual_transfer_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_core_body_progress_*.json'):
    import zipfile as core_body_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_scheduled_batch_migrating_and_complete_physical_core_body_checked'
    assert progress['new_statements']==41 and progress['baseline_named_statements']==988 and progress['named_statements']==1029
    assert progress['named_modules']==229 and progress['closure_modules']==984
    assert all(progress[key] for key in ['actual_counter_zero_and_arbitrary_transfer_batch','actual_four_transfer_scheduled_put_and_erase',
        'actual_migrating_frame_finish_and_core_tag_dispatch','exact_physical_core_body_frame_heap_and_acceptance',
        'actual_observations_and_intermediate_Valid_constructed','original_theorem_headers_and_costs_preserved_after_freeze',
        'generic_batch_equations_uniqueness_and_actual_full_refinement_checked'])
    assert progress['retired_uncompiled_specializations']==['run_succ','run_unique']
    assert not any(progress[key] for key in ['runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='core_body' and spec['new_statements']==41
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==41
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==20
    with core_body_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_core_entry_progress_*.json'):
    import zipfile as core_entry_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_initial_boot_partial_capture_normalization_and_complete_PhysicalCore_checked'
    assert progress['previous_goal_turn']=='progress' and progress['new_statements']==38 and progress['baseline_named_statements']==1029
    assert progress['named_statements']==1067 and progress['named_modules']==241 and progress['closure_modules']==996
    assert all(progress[key] for key in ['actual_input_limit_capture_and_four_counter_boot',
        'exact_partial_frame_capture_preserving_saved_packet_and_arguments','actual_normalized_counter_reinitialization',
        'initial_ControlRep_OwnedRep_Current_and_next_Valid_derived','complete_original_PhysicalCore_execute_state_frame_heap_acceptance'])
    assert not any(progress[key] for key in ['runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='core_entry' and spec['new_statements']==38
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==38
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==11
    assert progress['selected_bounds']['boot']==1864 and progress['selected_bounds']['partial_frame_capture']==840
    assert progress['selected_bounds']['counters']==192 and progress['selected_bounds']['complete_entry']=='A+4856'
    with core_entry_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_step_dispatch_progress_*.json'):
    import zipfile as step_dispatch_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_entry_protected_Core_return_commit_and_dispatch_checked'
    assert progress['previous_goal_turn']=='progress' and progress['new_statements']==39 and progress['baseline_named_statements']==1067
    assert progress['named_statements']==1106 and progress['named_modules']==259 and progress['closure_modules']==1014
    assert all(progress[key] for key in ['actual_argument_and_return_input_preparation','input_independent_ingress_with_derived_observations',
        'actual_producer_prefix','complete_actual_Core_inside_protected_call','actual_return_commit_and_both_dispatch_branches',
        'every_intermediate_Incoming_and_Valid_derived','dispatch_next_frame_is_explicit_input'])
    assert not any(progress[key] for key in ['complete_actual_frontend','complete_actual_Step_and_initialized_History',
        'runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='step_dispatch' and spec['new_statements']==39
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==39
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==16
    assert progress['selected_bounds']['argument']==1392 and progress['selected_bounds']['marshal']==3525
    assert progress['selected_bounds']['return_ingress']==1797 and progress['selected_bounds']['commit']=='A+3476'
    with step_dispatch_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_producer_progress_*.json'):
    import zipfile as producer_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_complete_selector_candidate_and_PhysicalProducer_start_checked'
    assert progress['previous_goal_turn']=='progress' and progress['new_statements']==48 and progress['baseline_named_statements']==1106
    assert progress['named_statements']==1154 and progress['named_modules']==277 and progress['closure_modules']==1032
    assert all(progress[key] for key in ['all_original_arithmetic_and_decision_branches','actual_protected_selector_and_candidate',
        'all_candidate_instructions_and_both_validity_branches','actual_RAM_flag_bits_salt_and_capacity_observations',
        'complete_original_PhysicalProducer_start_stored_memory_and_Option_Made','every_intermediate_Valid_derived',
        'selected_counts_exclude_host_RAM_observation_decoding_and_packaging'])
    assert not any(progress[key] for key in ['desired_candidate_is_supplied','complete_actual_ready_frontend','complete_actual_Step_and_initialized_History',
        'runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='producer' and spec['new_statements']==48
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==48
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==17
    assert progress['selected_bounds']['arithmetic']==192 and progress['selected_bounds']['source_program']==40
    assert progress['selected_bounds']['candidate_compute']==1962 and progress['selected_bounds']['candidate_result']==2199
    with producer_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_frame_preparation_progress_*.json'):
    import zipfile as frame_preparation_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_all_frame_fields_reservation_and_PhysicalPreparation_prepare_checked'
    assert progress['previous_goal_turn']=='progress' and progress['new_statements']==54 and progress['baseline_named_statements']==1154
    assert progress['named_statements']==1208 and progress['named_modules']==295 and progress['closure_modules']==1050
    assert all(progress[key] for key in ['actual_all_15_frame_fields_and_four_context_fields','original_current_frame_plans_and_19_instruction_load_caller',
        'actual_computed_product_comparison','all_original_preparation_tests_instructions_decisions_and_refusal_paths',
        'complete_original_PhysicalPreparation_prepare_stored_memory_and_Option_Frame','every_intermediate_observation_and_Valid_derived',
        'selected_counts_exclude_host_RAM_observation_decoding_and_packaging'])
    assert not any(progress[key] for key in ['desired_next_frame_is_supplied','complete_actual_birth_metadata_install_and_ready','complete_actual_Step_and_initialized_History',
        'runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='frame_preparation' and spec['new_statements']==54
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==54
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==18
    assert progress['selected_bounds']['frame_fields']==600 and progress['selected_bounds']['computed_guard']==197
    assert progress['selected_bounds']['input_load']==576 and progress['selected_bounds']['context_fields']==160
    with frame_preparation_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_ready_frontend_progress_*.json'):
    import zipfile as ready_frontend_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_birth_metadata_ready_and_PhysicalLifecycle_front_checked'
    assert progress['previous_goal_turn']=='progress' and progress['new_statements']==29 and progress['baseline_named_statements']==1208
    assert progress['named_statements']==1237 and progress['named_modules']==308 and progress['closure_modules']==1063
    assert all(progress[key] for key in ['actual_birth_load_selection_and_protected_restore','actual_metadata_input_ingress_caller_frame_read_and_restore',
        'all_original_installation_and_absence_branches','actual_normalization_and_current_frame_read',
        'complete_original_PhysicalLifecycle_front_stored_memory_and_next_Frame','original_partial_frame_capture_preserves_packet_arguments',
        'every_intermediate_observation_and_Valid_derived','selected_counts_exclude_host_RAM_observation_decoding_and_packaging'])
    assert not any(progress[key] for key in ['desired_next_frame_is_supplied','complete_actual_Step_and_initialized_History',
        'runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract','whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='ready_frontend' and spec['new_statements']==29
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==29
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==13
    with ready_frontend_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_complete_step_progress_*.json'):
    import zipfile as complete_step_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_computed_update_call_and_physical_History_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(10,1237,1247,312,1067)
    assert all(progress[key] for key in ['actual_computed_frontend_is_in_update_pipeline','complete_update_refines_original_OwnedNativeStep_reference',
        'actual_returned_frame_and_acceptance_checked','every_intermediate_observation_and_Valid_derived','selected_counts_exclude_host_RAM_observation_decoding_and_packaging',
        'PhysicalStep_geometry_continuation_and_History_from_valid_state_complete'])
    assert not any(progress[key] for key in ['desired_next_frame_is_supplied','actual_graph_initialization_constructor_complete',
        'future_desired_output_cost_preservation_contract','whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='complete_step' and spec['new_statements']==10
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==10
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==3
    with complete_step_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_initialized_history_progress_*.json'):
    import zipfile as initialized_history_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='actual_CPU_initializer_derives_Sound_and_initialized_History_matches_both_starts_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(24,1247,1271,322,1077)
    assert progress['previous_goal_turn']=='progress'
    assert all(progress[key] for key in ['original_seed_entry_return_and_protection','complete_stored_PhysicalInitialize_initial',
        'actual_initializer_derives_initialized_frame_Sound_stack_SP_and_heap','actual_initialized_History_matches_Interior_and_Physical_start',
        'every_intermediate_observation_and_Valid_derived','selected_counts_exclude_host_RAM_observation_decoding_and_packaging'])
    assert not any(progress[key] for key in ['initialized_Sound_is_supplied','starting_CPU_RAM_ROMCache_physicalStack_layout_is_constructed',
        'desired_next_frame_is_supplied','runtime_selects_semantic_input_or_reference','future_desired_output_cost_preservation_contract',
        'whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='initialized_history' and spec['new_statements']==24
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==24
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==9
    with initialized_history_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose)\b|\bcharge\b|\bevents\b|\bClassical\b|\(input\s*:\s*Input\b',definitions[0])

for progress_path in HERE.glob('R11_constructed_start_progress_*.json'):
    import zipfile as constructed_start_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='constructed_RAM_ROM_CPU_empty_stack_and_resident_initialized_History_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(18,1271,1289,327,1082)
    assert progress['previous_goal_turn']=='progress'
    assert all(progress[key] for key in ['explicit_pointwise_input_memory_typed_representation','original_ROM_image_and_directory_constructed',
        'CPU_bank_core_control_ROMCache_owned_Ready_Valid_constructed','empty_physical_stack_and_source_input_constructed',
        'actual_resident_history_matches_Interior_and_Physical_start','pointwise_input_encoding_not_costed_graph_loader','no_new_selected_runtime_bound_claimed'])
    assert not any(progress[key] for key in ['CPU_RAM_ROMCache_or_physicalStack_representation_is_supplied','initialized_Sound_is_supplied',
        'future_desired_output_cost_contract','semantic_executor_used_for_initialization_or_updates','literal_executed_constructor_cost_proved',
        'graph_to_resident_input_finite_loading_cost_proved','allocated_space_proved','whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='constructed_start' and spec['new_statements']==18
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==18
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['construction_and_runtime_inventory'])==5
    with constructed_start_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['construction_and_runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose|reference)\b|\bcharge\b|\bevents\b|\bClassical\b',definitions[0])

for progress_path in HERE.glob('R11_history_charge_progress_*.json'):
    progress=read(progress_path.name)
    assert progress['status']=='C02_1_actual_initialized_History_selected_charge_and_derived_core_reference_trace_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(10,1317,1327,338,1093)
    assert progress['delivery_obligation']=='C02.1' and progress['previous_goal_turn']=='progress'
    assert all(progress[key] for key in ['actual_state_only_History_unchanged','measurement_erasure_to_same_runtime',
        'complete_theorem_headers_including_let_conclusions_equal_to_first_source',
        'actual_intermediate_call_states_and_selected_charges_threaded','every_budget_derived_from_actual_call_correct_cost',
        'exact_one_reference_budget_per_edit','actual_initializer_and_executed_startup_composed','resident_starting_representation_derived',
        'final_semantics_and_selected_charge_report_proved_together','trace_reference_core_and_frame_constrained'])
    assert not any(progress[key] for key in ['trace_auxiliary_control_fields_fixed','deterministic_ABI_history_work_domination_proved',
        'complete_controller_source_host_cost_proved','graph_expected_time_proved','allocated_RAM_proved',
        'future_desired_output_cost_or_budget_trace_premise','limits_changed','full_imported_kernel_invoked','whole_paper_verified'])
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert len(progress['concluding_types'])==10 and len(progress['source_inventory'])==4

for progress_path in HERE.glob('R11_budget_work_progress_*.json'):
    import zipfile as budget_work_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='C02_3_actual_resident_selected_charge_dominated_by_deterministic_ABI_work_checked'
    assert progress['delivery_obligation']=='C02.3'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(43,1327,1370,345,1100)
    assert all(progress[key] for key in ['complete_headers_and_cost_definitions_unchanged_from_first_source',
        'actual_state_only_runtime_unchanged','pointwise_budget_comparison_for_every_physical_control_state',
        'actual_continuations_initializer_and_resident_construction_composed','closed_universal_Nat_factor',
        'final_semantics_and_deterministic_selected_charge_proved_together'])
    assert not any(progress[key] for key in ['auxiliary_Trace_uniqueness_or_all_Trace_sums_claimed',
        'future_desired_output_cost_or_budget_trace_premise','complete_controller_source_host_cost_proved',
        'graph_expected_time_proved','allocated_RAM_proved','full_imported_kernel_invoked','limits_changed','whole_paper_verified'])
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert len(progress['concluding_types'])==43 and len(progress['source_inventory'])==7
    from public_type_blocks import index_type_blocks
    with budget_work_zipfile.ZipFile(out/'results.zip') as result:
        printed_blocks=index_type_blocks(result.read('PublicTypes.log').decode())
    for name,value in progress['concluding_types'].items():
        assert printed_blocks[name]==[value]
    with budget_work_zipfile.ZipFile(out/'sources.zip') as archive, budget_work_zipfile.ZipFile(HERE/'R11_public_component_926/sources.zip') as baseline:
        for row in progress['source_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            original=baseline.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']
            headers=re.findall(r'^theorem .*?(?=\s*:=\s*by\b)',source.decode(),re.M|re.S)
            assert headers==re.findall(r'^theorem .*?(?=\s*:=\s*by\b)',original.decode(),re.M|re.S)
            assert [hashlib.sha256(text.encode()).hexdigest() for text in headers]==row['entire_theorem_header_sha256']
            definitions=re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert definitions==re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',original.decode(),re.M|re.S)

for progress_path in HERE.glob('R11_controller_branch_progress_*.json'):
    import zipfile as controller_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_controller_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_2b_two_actual_lookup_branches_finite_RAM_state_and_exact_selected_charge_checked'
    assert progress['delivery_obligation']=='C02.2'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(5,1370,1375,347,1102)
    assert all(progress[key] for key in ['complete_headers_and_definitions_unchanged_from_first_source',
        'actual_state_only_runtime_unchanged','full_raw_state_equality','exact_selected_charge_equality',
        'original_allowance_plus_665_derived_from_initial_representation'])
    assert not any(progress[key] for key in ['supplied_desired_output_cost_or_branch_premise',
        'complete_C02_2_inventory','outer_lookup_loop_implemented','complete_controller_source_host_cost_proved',
        'full_imported_kernel_invoked','limits_changed','whole_paper_verified'])
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_controller_component(HERE,progress['check'])['new_statements']==5
    assert len(progress['concluding_types'])==5 and len(progress['source_inventory'])==2
    with controller_zipfile.ZipFile(out/'results.zip') as result:
        printed_blocks=index_type_blocks(result.read('PublicTypes.log').decode())
    for name,value in progress['concluding_types'].items():
        assert printed_blocks[name]==[value]
    controller=read('C02_CONTROLLER_CARD.json')
    assert controller['status']=='in_progress' and len(controller['substeps'])==6
    assert all(row['status']=='open' for row in controller['substeps'])
    assert controller['branch_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_lookup_control_progress_*.json'):
    import zipfile as lookup_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_lookup_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_2b_finite_lookup_control_original_counter_actual_fuel_and_edge_cost_checked'
    assert progress['delivery_obligation']=='C02.2'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(17,1375,1392,353,1108)
    assert all(progress[key] for key in ['complete_headers_and_definitions_frozen_at_962',
        'all_15_original_interfaces_preserved','state_only_runtime_and_finite_code_unchanged',
        'original_counter_expression_machine_checked','actual_register_word_exit',
        'actual_RAM_fuel_decrease_instantiated','full_original_lookup_runtime_equality','conditional_and_backward_edges_charged'])
    assert not any(progress[key] for key in ['supplied_future_output_cost_or_termination_premise',
        'encoded_source_creation_or_placement_verified','whole_pipeline_calls_new_loop',
        'complete_controller_source_host_cost_proved','graph_expected_time_proved','allocated_RAM_proved',
        'full_imported_kernel_invoked','limits_changed','whole_paper_verified'])
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_lookup_component(HERE,progress['check'])['new_statements']==17
    assert len(progress['concluding_types'])==17 and len(progress['source_inventory'])==6
    with lookup_zipfile.ZipFile(out/'results.zip') as result:
        printed_blocks=index_type_blocks(result.read('PublicTypes.log').decode())
    for name,value in progress['concluding_types'].items():
        assert printed_blocks[name]==[value]
    review=ROOT/progress['source_interface_review']['path']
    assert sha(review)==progress['source_interface_review']['sha256']
    assert json.loads(review.read_text(encoding='utf-8'))['all_15_original_statement_headers_and_state_only_runtime_preserved']
    controller=read('C02_CONTROLLER_CARD.json')
    assert controller['status']=='in_progress' and all(row['status']=='open' for row in controller['substeps'])
    assert controller['lookup_factored_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_costed_start_progress_*.json'):
    import zipfile as costed_start_zipfile
    progress=read(progress_path.name)
    assert progress['status']=='executed_metadata_ROM_CPU_startup_exact_selected_charge_in_actual_initialized_History_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(28,1289,1317,334,1089)
    assert progress['previous_goal_turn']=='progress'
    assert all(progress[key] for key in ['finite_metadata_program_full_state_equivalence_to_original_loop','metadata_values_installed_from_actual_executed_state',
        'actual_loader_and_RAM_write_programs','all85_CPU_words_installed_by_executed_operations','initial_bank_control_Cache_ownership_Ready_Valid_derived',
        'actual_initialized_history_uses_counted_startup','final_history_semantics_and_startup_charge_proved_together','selected_executed_startup_count_proved',
        'width_dependent_source_size_disclosed'])
    assert not any(progress[key] for key in ['CPU_RAM_ROMCache_or_initialized_Sound_is_supplied','future_desired_output_cost_contract',
        'runtime_uses_cost_writer_or_semantic_executor','source_AST_construction_or_total_init_runtime_proved','all_construction_source_nodes_proved',
        'stored_code_space_proved','allocated_RAM_proved','whole_paper_verified','limits_changed','full_imported_kernel_invoked'])
    assert progress['selected_counts']==dict(metadata='5*d+7',ROM_directory='30*N+490',CPU_words=255,total='5*d+30*N+752')
    assert progress['metadata_primitive_source_nodes']=='10*d+13' and progress['new_accepted_proof_credit']==0 and len(progress['remaining'])==6
    out=HERE/f'R11_public_component_{progress["check"]}'
    spec=read((out/'spec.json').relative_to(HERE).as_posix())
    assert spec['component']=='costed_start' and spec['new_statements']==28
    assert sum(row['new_statements'] for row in progress['itemized_progress'])==28
    assert set(module for row in progress['itemized_progress'] for module in row['modules'])==set(spec['new_modules'])
    for row in progress['itemized_progress']:
        assert row['new_statements']==sum(len(spec['theorem_names'][module]) for module in row['modules'])
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256'] and len(progress['runtime_inventory'])==7
    with costed_start_zipfile.ZipFile(out/'sources.zip') as archive:
        for row in progress['runtime_inventory']:
            source=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(source).hexdigest()==row['source_sha256']==spec['source_sha256'][row['module']]
            definitions=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',source.decode(),re.M|re.S)
            assert len(definitions)==1 and hashlib.sha256(definitions[0].encode()).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile|choose|reference)\b|\bcharge\b|\bevents\b|\bClassical\b',definitions[0])

for review_path in HERE.glob('R11_public_card_review_*.json'):
    review=read(review_path.name)
    lo,hi=review['attempt_range']
    if lo<806:
        continue
    import zipfile as round_zipfile
    assert hi-lo==5 and len(review['evidence'])==6
    assert review['nonadditive_new_statements']==review['checked_exit_named_statements']-review['checked_entry_named_statements']
    assert len(review['full_deliverables'])==6 and review['full_deliverables_closed']==0
    assert not review['whole_paper_verified'] and not review['limits_changed'] and review['goal_continues']
    assert [row['attempt'] for row in review['evidence']]==list(range(lo,hi+1))
    for row in review['evidence']:
        checked=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(checked/'sources.zip')==row['source_sha256'] and sha(checked/'results.zip')==row['results_sha256']
        round_specification=read(f'R11_public_component_{row["attempt"]}/spec.json')
        round_observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert round_observed['unit']['MainPID']=='0' and round_observed['progress']['stage']==row['status']
        assert row['accepted_proof_credit']==0
        with round_zipfile.ZipFile(checked/'sources.zip') as original,round_zipfile.ZipFile(checked/'results.zip') as returned:
            assert json.loads(returned.read('transport.json'))==round_specification
            for module in round_specification['new_modules']:
                data=original.read('source/'+module+'.lean')
                assert data==returned.read('source/'+module+'.lean')
                assert hashlib.sha256(data).hexdigest()==round_specification['source_sha256'][module]

front_review=HERE/'R11_public_card_review_776_781.json'
if front_review.exists():
    review=read(front_review.name)
    assert review['attempt_range']==[776,781] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==36
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    assert [row['attempt'] for row in review['evidence']]==list(range(776,782))
    assert [row['status'] for row in review['evidence']]==['complete','failed','complete','failed','failed','failed']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    previous=read('R11_public_bank_front_RAM_review_776.json')
    successor=read('R11_public_unlink_depth_RAM_review_782.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['review_sha256']==sha(front_review) and previous['deliverables']==successor['deliverables']
    assert successor['source_screen_entry_statements']==631 and not successor['whole_paper_verified']

unlink_review=HERE/'R11_public_card_review_782_787.json'
if unlink_review.exists():
    review=read(unlink_review.name)
    assert review['attempt_range']==[782,787] and review['full_deliverables_closed']==0
    assert review['checked_entry_named_statements']==review['checked_exit_named_statements']==631
    assert review['nonadditive_new_statements']==0 and not review['completed_components']
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    assert [row['attempt'] for row in review['evidence']]==list(range(782,788))
    assert all(row['status']=='failed' and row['accepted_proof_credit']==0 for row in review['evidence'])
    import zipfile as unlink_review_zipfile
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']=='failed'
        with unlink_review_zipfile.ZipFile(out/'results.zip') as archive:
            for failure in row['failures']:
                log=archive.read('compile_'+failure['module']+'.log')
                assert hashlib.sha256(log).hexdigest()==failure['log_sha256']
    previous=read('R11_public_unlink_depth_RAM_review_782.json')
    successor=read('R11_public_unlink_transfer_RAM_review_788.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['review_sha256']==sha(unlink_review) and previous['deliverables']==successor['deliverables']
    assert successor['source_screen_entry_statements']==631 and not successor['whole_paper_verified']

if (HERE/'R11_unlink_diagnostic_788.json').exists():
    from record_r11_unlink_diagnostic_788 import validate as validate_unlink_diagnostic_788
    assert read('R11_unlink_diagnostic_788.json')==validate_unlink_diagnostic_788()

scalar_review=HERE/'R11_public_card_review_788_793.json'
if scalar_review.exists():
    review=read(scalar_review.name)
    assert review['attempt_range']==[788,793] and review['full_deliverables_closed']==0
    assert review['checked_entry_named_statements']==review['checked_exit_named_statements']==631
    assert review['nonadditive_new_statements']==0 and not review['completed_components']
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    assert [row['attempt'] for row in review['evidence']]==list(range(788,794))
    assert [row['diagnostic_only'] for row in review['evidence']]==[True,False,False,False,True,False]
    assert review['diagnostic_792_failed_probes']==['cost_projection_from_checked_profile','charge_definitional_equality','charge_projection_with_explicit_unfolding']
    assert 'profile_cost_projection_without_charge_alias' in review['diagnostic_792_no_error_probes']
    import zipfile as scalar_review_zipfile
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']=='failed'
        with scalar_review_zipfile.ZipFile(out/'results.zip') as archive:
            for failure in row['failures']:
                assert hashlib.sha256(archive.read('compile_'+failure['module']+'.log')).hexdigest()==failure['log_sha256']
    previous=read('R11_public_unlink_transfer_RAM_review_788.json')
    successor=read('R11_public_unlink_scalar_RAM_review_794.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['review_sha256']==sha(scalar_review) and previous['deliverables']==successor['deliverables']
    assert successor['source_screen_entry_statements']==631 and not successor['whole_paper_verified']

for progress_path in HERE.glob('R11_unlink_round_progress_*.json'):
    import zipfile as unlink_round_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==20 and progress['same_UnlinkFlow_flow_instantiated_with_actual_CPU_procedures']
    assert progress['refines_actual_WordHashUnlinkMachine_advance_not_unused_historical_advance']
    assert progress['all_generic_flow_premises_discharged_by_actual_leaf_proofs'] and progress['state_only_branch_erasure_checked']
    assert progress['full_bank_CoreRep_Cache_continuations'] and progress['preserved_frame']==['limit','counters','depth','incoming','owned']
    assert progress['original_continueProgram_push_callback_and_decrementFuel_preserved'] and progress['actual_RAM_fuel_strict_decrease_from_real_more_fuel']
    assert not progress['generic_decreases_field_or_desired_cost_contract_assumed']
    assert progress['primitive_charges']==dict(zero_guard=77,pair_guard=117,kernel_allowance_addend=55,continue_allowance_addend=2295,stored_tag=8,final_tag_test=13,advance_allowance_factor=2,advance_addend=2706,round_allowance_factor=2,round_addend=2719)
    assert progress['runtime_and_profile_definition_bodies_unchanged_from_779'] and progress['charge_abbreviation_experiment_failed_and_reverted']
    assert progress['every_other_statement_header_byte_preserved'] and progress['exact_scalar_statement_expansion']['attempt']==794
    assert not progress['depth_descent_resume_unwind_prefix_suffix_and_full_unlink_verified']
    assert not progress['initial_physical_bank_input_construction_verified'] and not progress['finite_stored_controller_verified']
    assert not progress['source_construction_and_simultaneous_RAM_verified'] and not progress['enclosing_Core_Step_initialized_History_verified']
    assert not progress['graph_expected_time_verified'] and not progress['ordinary_BFS_and_both_papers_complete']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==6
    with unlink_round_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])
    for failed in progress['failed_inputs']:
        failed_out=HERE/f'R11_public_component_{failed["attempt"]}'
        assert sha(failed_out/'sources.zip')==failed['source_sha256'] and sha(failed_out/'results.zip')==failed['results_sha256']
        assert failed['accepted_proof_credit']==0 and read(f'R11_public_component_{failed["attempt"]}/observation.json')['unit']['MainPID']=='0'

for progress_path in HERE.glob('R11_depth_progress_*.json'):
    import zipfile as depth_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==30 and progress['same_six_BackendDepth_bump_operations_and_original_DepthTest_lowered']
    assert progress['effects_equal_original_depth_programs'] and progress['full_bank_CoreRep_Cache_continuations']
    assert progress['preserved_frame']==['limit','counters','incoming','owned'] and progress['depth_word_stored_in_existing_CPU_bank']
    assert progress['typed_depth_iff_actual_input_RAM_observation'] and progress['readiness_accepts_arbitrary_depth_words_without_typing_or_zero_premise']
    assert progress['typed_reference_result_requires_explicit_actual_input_RAM_typing'] and progress['depth_initialization_discharge_pending']
    assert progress['actual_RAM_fuel_unchanged_for_bump_and_test'] and progress['test_flag_equals_actual_RAM_depth_zero']
    assert progress['exact_primitive_counts']==dict(up=29,down=30,depth_test=12) and progress['subtraction_borrow_branches_counted']
    assert progress['original_runtime_definitions_and_theorem_headers_frozen_from_795']
    assert not progress['original_clears_descent_unwind_and_full_unlink_verified']
    assert not progress['initial_physical_bank_input_construction_verified'] and not progress['finite_stored_controller_verified']
    assert not progress['source_construction_and_simultaneous_RAM_verified'] and not progress['enclosing_Core_Step_initialized_History_verified']
    assert not progress['graph_expected_time_verified'] and not progress['ordinary_BFS_and_both_papers_complete']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==4
    with depth_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])
    failed=progress['failed_input'];failed_out=HERE/f'R11_public_component_{failed["attempt"]}'
    assert sha(failed_out/'sources.zip')==failed['source_sha256'] and sha(failed_out/'results.zip')==failed['results_sha256']
    assert read(f'R11_public_component_{failed["attempt"]}/observation.json')['unit']['MainPID']=='0'

for review_name,span,entry,exit_count,delta,stages,previous_name,successor_name in [
    ('R11_public_card_review_794_799.json',[794,799],631,681,50,['complete','failed','complete','failed','failed','failed'],'R11_public_unlink_scalar_RAM_review_794.json','R11_public_descent_unwind_RAM_review_800.json'),
    ('R11_public_card_review_800_805.json',[800,805],681,701,20,['failed']*5+['complete'],'R11_public_descent_unwind_RAM_review_800.json','R11_public_resume_unwind_RAM_review_806.json')]:
    review_path=HERE/review_name
    if review_path.exists():
        review=read(review_name)
        assert review['attempt_range']==span and review['full_deliverables_closed']==0
        assert review['checked_entry_named_statements']==entry and review['checked_exit_named_statements']==exit_count
        assert review['nonadditive_new_statements']==delta==exit_count-entry and len(review['full_deliverables'])==6
        assert not review['limits_changed'] and not review['whole_paper_verified'] and review['goal_continues']
        assert [row['attempt'] for row in review['evidence']]==list(range(span[0],span[1]+1))
        assert [row['status'] for row in review['evidence']]==stages
        import zipfile as descent_review_zipfile
        for row in review['evidence']:
            reviewed_out=HERE/f'R11_public_component_{row["attempt"]}'
            assert sha(reviewed_out/'sources.zip')==row['source_sha256'] and sha(reviewed_out/'results.zip')==row['results_sha256']
            observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
            assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
            with descent_review_zipfile.ZipFile(reviewed_out/'results.zip') as archive:
                for failure in row['failures']:
                    assert hashlib.sha256(archive.read('compile_'+failure['module']+'.log')).hexdigest()==failure['log_sha256']
        previous=read(previous_name);successor=read(successor_name)
        assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
        assert previous['review_sha256']==sha(review_path) and previous['deliverables']==successor['deliverables']
        assert successor['source_screen_entry_statements']==exit_count and not successor['whole_paper_verified']

for progress_path in HERE.glob('R11_descent_progress_*.json'):
    import zipfile as descent_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==20 and progress['same_original_two_step_initialProgram_lowered']
    assert progress['initializer_accepts_arbitrary_incoming_depth'] and progress['initializer_establishes_actual_RAM_typed_zero']
    assert progress['same_original_round_then_increment_descent_order'] and progress['termination_derived_from_actual_RAM_fuel']
    assert not progress['desired_decreases_or_cost_contract_assumed'] and progress['full_bank_CoreRep_Cache_and_typed_depth_continuations']
    assert progress['preserved_frame']==['limit','counters','incoming','owned'] and progress['terminal_load_clear_effects_carried_into_reference_result']
    assert progress['same_WordHashUnlinkMachine_descend_and_visits'] and progress['all_abstract_loop_premises_discharged_by_actual_step_and_source_equations']
    assert progress['state_only_loop_erasure'] and progress['actual_initialized_final_RAM_depth_plus_one_equals_source_visits']
    assert progress['primitive_bounds']==dict(initializer=7,step_allowance_factor=2,step_addend=2748,total='(2*A+2748)*WordHashUnlinkMachine.visits',initialized_addend=7)
    assert progress['original_runtime_definitions_and_theorem_headers_frozen_from_797']
    assert not progress['both_original_clear_call_sites_composed_in_full_unlink'] and not progress['resume_unwind_prefix_suffix_and_full_unlink_verified']
    assert not progress['initial_physical_bank_input_construction_verified'] and not progress['finite_stored_controller_verified']
    assert not progress['source_construction_and_simultaneous_RAM_verified'] and not progress['enclosing_Core_Step_initialized_History_verified']
    assert not progress['graph_expected_time_verified'] and not progress['ordinary_BFS_and_both_papers_complete']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==4
    with descent_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])
    for failed in progress['failed_inputs']:
        failed_out=HERE/f'R11_public_component_{failed["attempt"]}'
        assert sha(failed_out/'sources.zip')==failed['source_sha256'] and sha(failed_out/'results.zip')==failed['results_sha256']
        assert failed['accepted_proof_credit']==0 and read(f'R11_public_component_{failed["attempt"]}/observation.json')['unit']['MainPID']=='0'

put_review=HERE/'R11_public_card_review_770_775.json'
if put_review.exists():
    review=read(put_review.name)
    assert review['attempt_range']==[770,775] and review['full_deliverables_closed']==0
    assert review['checked_exit_named_statements']-review['checked_entry_named_statements']==review['nonadditive_new_statements']==16
    assert len(review['full_deliverables'])==6 and not review['limits_changed'] and not review['whole_paper_verified']
    assert [row['attempt'] for row in review['evidence']]==list(range(770,776))
    assert [row['status'] for row in review['evidence']]==['failed']*4+['complete','failed']
    for row in review['evidence']:
        out=HERE/f'R11_public_component_{row["attempt"]}'
        assert sha(out/'sources.zip')==row['source_sha256'] and sha(out/'results.zip')==row['results_sha256']
        observed=read(f'R11_public_component_{row["attempt"]}/observation.json')
        assert observed['unit']['MainPID']=='0' and observed['progress']['stage']==row['status']
    previous=read('R11_public_put_branches_RAM_review_770.json')
    successor=read('R11_public_bank_front_RAM_review_776.json')
    assert previous['status']=='reviewed_incomplete' and previous['bounded_card_review_performed']
    assert previous['review_sha256']==sha(put_review) and previous['deliverables']==successor['deliverables']
    assert successor['source_screen_entry_statements']==595 and not successor['whole_paper_verified']
for progress_path in HERE.glob('R11_payload_progress_*.json'):
    import zipfile as payload_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==12 and progress['same_BackendPayload_program_lowered']
    assert progress['actual_RAM_payload_observation_transported_by_full_bank'] and not progress['payload_value_inferred_from_CoreRep_alone']
    assert progress['load_store_safety_and_intermediate_Cache_derived'] and progress['full_bank_CoreRep_Cache_continuations']
    assert progress['payload_charge']==dict(copy=8,register_write=23,total=31) and progress['bank_return_allowance_addend']==55
    assert not progress['enclosing_bank_incoming_setup_hash_verified'] and not progress['payload_observation_derived_through_original_front']
    assert not progress['finite_stored_controller_verified'] and not progress['source_construction_and_simultaneous_RAM_verified']
    assert not progress['enclosing_Core_Step_initialized_History_verified'] and not progress['graph_expected_time_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==3
    with payload_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

for progress_path in HERE.glob('R11_bank_front_progress_*.json'):
    import zipfile as front_zipfile
    progress=read(progress_path.name)
    assert progress['new_statements']==24 and progress['original_Ingress_instruction_and_list_lowered']
    assert progress['actual_incoming_RAM_word_coherence_transported_by_full_bank'] and progress['intermediate_load_store_safety_Cache_and_readiness_derived']
    assert progress['actual_incoming_words_and_payload_address_preserved_through_front_and_hash'] and progress['original_argument_setup_hash_payload_put_return_composed']
    assert progress['result']=='SAME PhysicalBank.put' and progress['full_bank_CoreRep_Cache_continuations'] and progress['stored_core_result_derived']
    assert progress['ingress_charge']==dict(move=4,write=23,per_instruction=27,original_program_length=79,original_program_total=2133)
    assert progress['hash_charge']==434 and progress['callback_allowance_addend']==55
    assert not progress['initial_physical_bank_input_construction_and_enclosing_frame_metadata_instantiation_verified']
    assert not progress['complete_CPU_unlink_and_other_controller_operations_verified'] and not progress['finite_stored_controller_verified']
    assert not progress['source_construction_and_simultaneous_RAM_verified'] and not progress['enclosing_Core_Step_initialized_History_verified'] and not progress['graph_expected_time_verified']
    assert not progress['whole_paper_verified'] and not progress['limits_changed'] and progress['new_accepted_proof_credit']==0
    assert sha(ROOT/progress['validation']['path'])==progress['validation']['sha256']
    failed=progress['failed_input'];failed_out=HERE/f'R11_public_component_{failed["attempt"]}'
    assert sha(failed_out/'sources.zip')==failed['source_sha256'] and sha(failed_out/'results.zip')==failed['results_sha256']
    assert read(f'R11_public_component_{failed["attempt"]}/observation.json')['unit']['MainPID']=='0'
    specification=read(f'R11_public_component_{progress["check"]}/spec.json')
    assert len(progress['runtime_inventory'])==5
    with front_zipfile.ZipFile(HERE/f'R11_public_component_{progress["check"]}/sources.zip') as archive:
        for row in progress['runtime_inventory']:
            data=archive.read('source/'+row['module']+'.lean')
            assert hashlib.sha256(data).hexdigest()==row['source_sha256']==specification['source_sha256'][row['module']]
            declarations=re.findall(r'^def '+row['definition']+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)',data.decode('utf-8'),re.M|re.S)
            assert len(declarations)==1 and hashlib.sha256(declarations[0].encode('utf-8')).hexdigest()==row['declaration_sha256']
            assert not re.search(r'\.(execute|profile)\b|\bcharge\b|\bcharged\b|\bevents\b',declarations[0])

for progress_path in HERE.glob('R11_unlink_control_progress_*.json'):
    import zipfile as unlink_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_unlink_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_2b_actual_finite_unlink_advance_state_and_selected_cost_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(15,1392,1407,358,1113)
    assert progress['complete_headers_definitions_and_Code_fields_frozen_at_964']
    assert progress['actual_four_guards_and_original_five_leaves'] and progress['nine_leaf_maps_instantiated']
    assert progress['full_original_advance_raw_state_equality'] and progress['exact_original_selected_charge_equality']
    for key in ['whole_unlink_descent_unwind_verified','whole_pipeline_calls_new_advance',
                'complete_controller_source_host_cost_proved','graph_expected_time_proved',
                'allocated_RAM_proved','limits_changed','full_imported_kernel_invoked','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_unlink_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with unlink_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==15
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    controller=read('C02_CONTROLLER_CARD.json')
    assert controller['unlink_advance_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_unlink_loop_progress_*.json'):
    import zipfile as unlink_loop_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_unlink_loop_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_A_composed_actual_unlink_control_original_state_fuel_depth_and_edge_charge_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(63,1407,1470,368,1123)
    for key in ['all_50_original_interfaces_and_runtime_definitions_preserved_or_proved_factored','seven_added_interfaces_frozen_at_975','six_generic_lift_interfaces_frozen_at_978',
                'actual_finite_resume_descent_and_unwind_composed','actual_stored_fuel_and_depth_decrease_instantiated',
                'full_original_initialized_unlink_state_equality','original_physical_unlink_refinement',
                'selected_conditionals_and_backward_edges_charged','pointwise_cost_le_two_times_actual_original_unlink_charge']:
        assert progress[key]
    for key in ['supplied_future_outcome_cost_readiness_or_termination_premise','whole_pipeline_calls_new_controller',
                'encoded_source_construction_or_placement_verified','complete_controller_source_host_cost_proved',
                'graph_expected_time_proved','allocated_RAM_proved','full_imported_kernel_invoked','limits_changed','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_unlink_loop_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with unlink_loop_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==63 and len(progress['source_inventory'])==10
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    assert read('C02_CONTROLLER_CARD.json')['unlink_controller_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_observation_progress_*.json'):
    import zipfile as observation_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_observation_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_B_actual_single_source_frame_and_decision_component_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(37,1470,1507,374,1129)
    for key in ['original_37_interfaces_runtime_definitions_and_Code_register_fields_preserved_with_reviewed_parser_repairs',
                'source_executed_once_with_four_actual_capture_atoms','actual_full_CPU_state_and_canonical_embedded_outputs',
                'actual_fifteen_field_frame_program','actual_original_decision_syntax_compiled']:
        assert progress[key]
    assert progress['extra_fixed_word_registers']==17
    assert progress['frame_charge']==dict(initialize=15,source_upper_bound=600,capture=60,terminal=1,total=676)
    for key in ['typed_word_lowering_in_new_runtime','dispatch_and_remaining_host_sites_closed','whole_pipeline_calls_new_programs',
                'encoded_source_construction_or_placement_verified','heap_frame_placement_verified',
                'complete_controller_source_host_cost_proved','graph_expected_time_proved','allocated_RAM_proved',
                'full_imported_kernel_invoked','limits_changed','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_observation_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with observation_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==37 and len(progress['source_inventory'])==6
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    assert read('C02_CONTROLLER_CARD.json')['observation_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_frame_control_progress_*.json'):
    import zipfile as frame_control_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_frame_control_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_B_actual_full_selector_frame_return_and_rejection_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(29,1507,1536,380,1135)
    for key in ['all_29_full_headers_and_runtime_definitions_frozen_at_991',
                'actual_complete_selector_save_normalize_decide_restore_composed','actual_original_CPU_Option_word_and_payload_refinement',
                'static_terminal_substitution_preserves_payload_and_eliminates_old_terminal_charge',
                'both_actual_frame_return_paths_composed','actual_rejection_restore_input_and_copies_composed']:
        assert progress[key]
    assert progress['extra_fixed_word_registers']==17
    for key in ['new_runtime_contains_Option_decode_or_logical_word_lower','complete_Option_Frame_dispatch_verified',
                'all_remaining_host_control_sites_closed','whole_pipeline_calls_new_programs',
                'source_construction_and_encoded_placement_verified','complete_controller_source_host_cost_proved',
                'graph_expected_time_proved','allocated_RAM_proved','full_imported_kernel_invoked','limits_changed','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_frame_control_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with frame_control_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==29 and len(progress['source_inventory'])==6
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    assert read('C02_CONTROLLER_CARD.json')['frame_control_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_word_producer_progress_*.json'):
    import zipfile as producer_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_producer_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_B1_complete_word_resident_selector_candidate_producer_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(30,1536,1566,388,1143)
    for key in ['all_30_interfaces_runtime_definitions_and_Program_fields_preserved_with_reviewed_parser_alpha_repairs',
                'actual_selector_to_candidate_composed','dynamic_selector_bits_transferred_by_one_actual_word_move',
                'original_copy_full_CPU_effect_and_operation_count_preserved',
                'all_original_candidate_arithmetic_and_both_tests_executed','actual_save_three_payload_reads_and_restore_composed',
                'full_original_CPU_Option_Made_and_three_canonical_words','raw_and_base_are_explicit_input_parameters']:
        assert progress[key]
    assert (progress['extra_word_registers'],progress['existing_fixed_output_registers'])==(0,17)
    assert progress['candidate_charge']=='CPUCandidate.charge+13' and progress['producer_charge']=='CPUProducer.charge/bound+17'
    for key in ['runtime_logical_selected_word_decode','runtime_code_construction_from_decoded_selected_bits',
                'full_frame_preparation_ready_accepted_dispatch_verified','whole_resident_pipeline_calls_new_programs',
                'source_construction_and_encoded_placement_verified','complete_controller_source_host_cost_proved',
                'graph_expected_time_proved','allocated_RAM_proved','full_imported_kernel_invoked','limits_changed','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_producer_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with producer_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==30 and len(progress['source_inventory'])==8
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    assert read('C02_CONTROLLER_CARD.json')['producer_development']['progress_sha256']==sha(progress_path)

for progress_path in HERE.glob('R11_word_preparation_progress_*.json'):
    import zipfile as preparation_zipfile
    from public_type_blocks import index_type_blocks
    from validate_r11_public_component import validate as validate_preparation_component
    progress=read(progress_path.name)
    assert progress['status']=='C02_B2_complete_finite_preparation_with_saved_Made_checked'
    assert (progress['new_statements'],progress['baseline_named_statements'],progress['named_statements'],progress['named_modules'],progress['closure_modules'])==(33,1566,1599,399,1154)
    for key in ['all_33_headers_runtime_definitions_and_datatype_fields_preserved',
                'actual_all_preparation_branches_and_stack_restore_composed','actual_dense_computed_guard_executed',
                'dynamic_destination_and_supplied_capacity_not_decoded','all_four_reservation_read_CPU_effects_preserved',
                'full_original_CPU_Option_and_canonical_fifteen_word_frame','actual_four_fixed_Made_save_assignments',
                'saved_Made_representation_derived_from_actual_B1_Agreement','present_is_static_terminal_branch_parameter',
                'supply_premise_describes_current_register_word']:
        assert progress[key]
    assert (progress['extra_fixed_word_registers'],progress['total_fixed_output_words'])==(4,21)
    assert (progress['core_charge_overhead'],progress['wrapper_charge_overhead'])==(84,88)
    for key in ['ready_install_and_full_accepted_dispatch_verified','whole_resident_pipeline_calls_new_program',
                'source_construction_and_encoded_placement_verified','complete_controller_source_host_cost_proved',
                'graph_expected_time_proved','allocated_RAM_proved','full_imported_kernel_invoked','limits_changed','whole_paper_verified']:
        assert not progress[key]
    out=HERE/f'R11_public_component_{progress["check"]}'
    assert sha(out/'sources.zip')==progress['source_sha256'] and sha(out/'results.zip')==progress['results_sha256']
    assert sha(out/'validation.json')==progress['validation_sha256']
    assert validate_preparation_component(HERE,progress['check'])==read(f'R11_public_component_{progress["check"]}/validation.json')
    with preparation_zipfile.ZipFile(out/'results.zip') as archive:
        types=index_type_blocks(archive.read('PublicTypes.log').decode())
    assert len(progress['concluding_types'])==33 and len(progress['source_inventory'])==11
    for name,value in progress['concluding_types'].items():
        assert types[name]==[value]
    assert read('C02_CONTROLLER_CARD.json')['preparation_development']['progress_sha256']==sha(progress_path)

with (HERE/'CLAIM_LEDGER.csv').open(encoding='utf-8-sig',newline='') as stream:
    csv_claims=list(csv.DictReader(stream))
assert len(csv_claims)==len(lookup)
for c in csv_claims:
    assert c['status']==lookup[c['id']]['status']
    assert c['owner_round']==lookup[c['id']]['owner_round']
with (HERE/'ROUND_LEDGER.csv').open(encoding='utf-8-sig',newline='') as stream:
    csv_rounds=list(csv.DictReader(stream))
assert len(csv_rounds)==20
for r in csv_rounds:
    assert r['status']==rounds[r['round']]['status']
    assert int(r['attempts_used'])==rounds[r['round']]['focused_attempts_used']

evidence=read('arxiv_scope_evidence.json')
for case in evidence['cases']:
    assert len(case['parent_or_level_changed_vertices'])==1 and case['distances_unchanged']
    assert case['changed_position_entries']==case['k']-1
    assert case['actual_selected_python_counts']['parent_reads']==case['k']

with tarfile.open(PRIVATE_HISTORY/'arxiv_2604_12370v1_source.tar','r:*') as original:
    original_text=original.extractfile('dynamicbfs.tex').read().decode('utf-8')
revised=revision_path.read_text(encoding='utf-8')
diff=''.join(difflib.unified_diff(original_text.splitlines(keepends=True),revised.splitlines(keepends=True),
              fromfile='arxiv:2604.12370v1/dynamicbfs.tex',tofile=plan['inputs']['arxiv_revised_path']))
(PRIVATE_HISTORY/'arxiv_manuscript_corrections.patch').write_text(diff,encoding='utf-8')
lex_results=[c for c in ledger['claims'] if c['paper']=='LexBFS' and c['kind']=='labelled_result']
lex_conjectures=[c for c in ledger['claims'] if c['paper']=='LexBFS' and c['kind']=='conjecture']
assert len(lex_results)+len(lex_conjectures)==len(labels)
lex_status_counts={status:sum(c['status']==status for c in lex_results)
                   for status in sorted({c['status'] for c in lex_results})}
checks=dict(status='passed_bookkeeping_and_source_pins',rounds=20,claims=len(lookup),
            labelled_lex_asserted_results=len(lex_results),
            labelled_lex_results_with_complete_fidelity=sum(c['complete'] for c in lex_results),
            labelled_lex_result_status_counts=lex_status_counts,
            declared_open_lex_conjectures=len(lex_conjectures),
            candidate_components_checked_against_current_source_bytes=True,
            original_arxiv_preserved=True,manuscript_revision_diff_saved=True,
            new_lean_proofs_claimed=False,whole_paper_verified=False,
            missing_completion_gates=[r['id'] for r in rounds.values() if not r['gate_passed']])
(HERE/'ledger_validation.json').write_text(json.dumps(checks,indent=2)+'\n',encoding='utf-8')
print(json.dumps(checks,indent=2))
