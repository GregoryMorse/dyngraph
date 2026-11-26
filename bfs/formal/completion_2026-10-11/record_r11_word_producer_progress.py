"""Record complete word-resident producer refinement, retaining whole-paper exits."""
from pathlib import Path
import hashlib
import json
import re
import runpy
import sys
import zipfile

H=Path(__file__).resolve().parent
ROOT=H.parents[2]
sys.path.insert(0,str(ROOT/'bfs/formal'))
from resource_limits import require_memory_budget
require_memory_budget()
from public_type_blocks import index_type_blocks
from producer_layout_999 import normalize
read=lambda path:json.loads(path.read_text(encoding='utf-8-sig'))
sha=lambda data:hashlib.sha256(data).hexdigest()
def write(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')

n=int(sys.argv[1])
out=H/f'R11_public_component_{n}'
spec,checked,current=[read(path) for path in [out/'spec.json',out/'validation.json',H/'CURRENT_PUBLIC_SOURCE.json']]
assert spec['component']=='ram_producer' and checked['new_statements']==30 and current['attempt']==n
assert (current['named_statements'],current['named_modules'],len(current['modules']))==(1566,388,1143)
assert not current['whole_paper_verified'] and not checked['full_imported_kernel_invoked']
assert sha((out/'sources.zip').read_bytes())==checked['source_archive_sha256']
assert sha((out/'results.zip').read_bytes())==checked['results_archive_sha256']
assert read(out/'observation.json')['unit']['MainPID']=='0'
review=read(H/'C02_producer_drafts_2026-11-05/REVIEW.json')
inventory=[]
patterns=[r'^theorem .*?(?=\s*:=\s*by\b)',r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',
    r'^inductive .*?(?=^inductive |^structure |^def |^theorem |^attribute |^section|^end |\Z)']
with zipfile.ZipFile(out/'sources.zip') as archive,zipfile.ZipFile(H/'R11_public_component_998/sources.zip') as original:
    for module in spec['new_modules']:
        data=archive.read('source/'+module+'.lean')
        text=data.decode()
        baseline=normalize(original.read('source/'+module+'.lean').decode(),review,module)
        for pattern in patterns:
            assert re.findall(pattern,text,re.M|re.S)==re.findall(pattern,baseline,re.M|re.S)
        assert sha(data)==current['source_sha256'][module]
        headers=re.findall(patterns[0],text,re.M|re.S)
        inventory.append(dict(module=module,source_sha256=sha(data),physical_lines=len(text.splitlines()),
            entire_theorem_header_sha256=[sha(header.encode()) for header in headers]))
with zipfile.ZipFile(out/'results.zip') as archive:
    types=index_type_blocks(archive.read('PublicTypes.log').decode())
concluding_types={name:types[name][0] for module in spec['new_modules'] for name in spec['theorem_names'][module]}
assert len(concluding_types)==30 and len(inventory)==8
assert all(name in concluding_types for name in review['targets'])
remaining=[
    'B2: compose actual full frame preparation,including target choice,computed tests,reservation,both frame-return paths and dynamic requested/destination words.',
    'B3: actual ready/resume,birth,metadata creation and frame installation with represented state and all payload controls.',
    'B4: actual protected accepted core/commit and both original Option(Frame) dispatch branches.',
    'B5: close inventory coverage and primitive comparison for every remaining executed host/interpreter operation.',
    'C02-C: executed or eliminated source construction/encoding/placement,raw/base resident loading,code footprint and reusable streaming input.',
    'C02-D: one shared complete-step execution and substitution through the same resident startup/initializer/whole History.',
    'C02-E: conjoin same-history output with complete source,construction,host/controller and operation count;compose C02.3 ABI work.',
    'C03-C10: actual graph binding,simultaneous allocated RAM,expectation,remaining LexBFS and corrected ordinary BFS,final audits/CI/artifact/referee/submission.']
progress=dict(status='C02_B1_complete_word_resident_selector_candidate_producer_checked',delivery_obligation='C02.2',
    delivery_package='C02-B',delivery_subpackage='B1',check=n,new_statements=30,baseline_named_statements=1536,
    named_statements=1566,named_modules=388,closure_modules=1143,source_inventory=inventory,concluding_types=concluding_types,
    targets=review['targets'],source_sha256=sha((out/'sources.zip').read_bytes()),results_sha256=sha((out/'results.zip').read_bytes()),
    validation_sha256=sha((out/'validation.json').read_bytes()),all_30_interfaces_runtime_definitions_and_Program_fields_preserved_with_reviewed_parser_alpha_repairs=True,
    actual_selector_to_candidate_composed=True,dynamic_selector_bits_transferred_by_one_actual_word_move=True,
    original_copy_full_CPU_effect_and_operation_count_preserved=True,all_original_candidate_arithmetic_and_both_tests_executed=True,
    actual_save_three_payload_reads_and_restore_composed=True,full_original_CPU_Option_Made_and_three_canonical_words=True,
    candidate_charge='CPUCandidate.charge+13',producer_charge='CPUProducer.charge/bound+17',
    extra_word_registers=0,existing_fixed_output_registers=17,
    runtime_logical_selected_word_decode=False,runtime_code_construction_from_decoded_selected_bits=False,
    raw_and_base_are_explicit_input_parameters=True,
    full_frame_preparation_ready_accepted_dispatch_verified=False,whole_resident_pipeline_calls_new_programs=False,
    source_construction_and_encoded_placement_verified=False,complete_controller_source_host_cost_proved=False,
    graph_expected_time_proved=False,allocated_RAM_proved=False,full_imported_kernel_invoked=False,limits_changed=False,
    new_accepted_proof_credit=0,whole_paper_verified=False,remaining=remaining)
pp=H/f'R11_word_producer_progress_{n}.json'
if pp.exists():
    assert read(pp)==progress
else:
    write(pp,progress)
(H/'R11_PUBLIC_WORD_PRODUCER.md').write_text('\n'.join([
    '# B1: complete word-resident producer','',
    '`RAMProducerProgram.correct_cost` composes the actual full selector and candidate, preserving the original '
    'complete CPU state, Option Made result and all three canonical payload words. Its selected operation count '
    'is at most the original producer bound plus 17;the pointwise theorem also bounds the actual original charge plus 17. '
    'Candidate save, input/body arithmetic, both validity tests, three payload reads and stack restore all execute '
    'in the new program. The candidate charge is exactly its original charge plus 13.','',
    'The selected bits word moves directly from the existing output bank into CPU scratch. '
    'The proof replaces the original leading literal with one ordinary word move and retains every following '
    'mask,store and write, with identical CPU effect and operation count. Execution does not decode the word or '
    'construct candidate code from its logical value. No new registers are added to the existing 17-word output bank.','',
    f'[All 30 exact types and immutable source/report hashes](R11_word_producer_progress_{n}.json).','',
    '**B1 component acceptance only.** B2–B5 and C02-C/D/E remain. Raw and base are explicit input parameters; '
    'resident loading and source construction/encoding/placement are still outstanding. The complete resident history, '
    'graph expectation and simultaneously allocated RAM are not verified by this component. No Python executable '
    'or performance result changed. Final fresh whole-source/imported-kernel acceptance remains C10;both papers remain incomplete.','',
    *['- '+item for item in remaining],'']),encoding='utf-8')
path=H/'C02_CONTROLLER_CARD.json'
card=read(path)
card['producer_development'].update(status='closed_component_source_types_axioms_final_audit_pending',exit_check=n,
    progress=pp.relative_to(ROOT).as_posix(),progress_sha256=sha(pp.read_bytes()))
card['accepted_component_statements']=sum(read(ROOT/row['progress'])['new_statements']
    for row in card.values() if isinstance(row,dict) and row.get('status','').startswith('closed_') and 'progress' in row)
card['next_concrete_endpoint']=remaining[0]+' Preserve B3-B5 and every C02-C/D/E/C03-C10 exit.'
card['C02_B_remaining_order']=remaining[:4]
breakdown=card['latest_source_check_breakdown']
assert breakdown['attempt']==n and not breakdown['failed_declarations']
breakdown['complete_target_accepted']=True
for row in breakdown['modules']:
    row['compilation_status']='accepted_component_source_types_axioms_final_audit_pending'
write(path,card)
hp=H/'PLANNING_HANDOFF.json'
handoff=read(hp)
handoff['producer_progress']=dict(path=pp.relative_to(ROOT).as_posix(),sha256=sha(pp.read_bytes()))
handoff['next_action']=card['next_concrete_endpoint']
active_path=ROOT/handoff['active_proof_card']
active=read(active_path)
active.update(working_delivery_card=path.relative_to(ROOT).as_posix(),next_target_obligation='C02.2',next_action=card['next_concrete_endpoint'])
active['first_work']=[card['next_concrete_endpoint'],'Use the exact B2-B5 order in bfs/PROOF_ROUND_QUEUE.md;both papers remain incomplete.']
write(active_path,active)
write(hp,handoff)
sys.argv=[str(H/'update_completion_ledger.py')]
runpy.run_path(sys.argv[0],run_name='__main__')
print(json.dumps(dict(check=n,B1_word_producer_checked=True,complete_C02_B=False,whole_paper_verified=False)))
