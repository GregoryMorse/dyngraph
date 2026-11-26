"""Record only the complete B2 CPU/result/cost/payload-preservation endpoint."""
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
read=lambda path:json.loads(path.read_text(encoding='utf-8-sig'))
sha=lambda data:hashlib.sha256(data).hexdigest()
def write(path,value):
    path.write_text(json.dumps(value,indent=2)+'\n',encoding='utf-8')

n=int(sys.argv[1])
out=H/f'R11_public_component_{n}'
spec,checked,current=[read(path) for path in [out/'spec.json',out/'validation.json',H/'CURRENT_PUBLIC_SOURCE.json']]
assert spec['component']=='ram_preparation' and checked['new_statements']==33 and current['attempt']==n
assert (current['named_statements'],current['named_modules'],len(current['modules']))==(1599,399,1154)
assert not current['whole_paper_verified'] and not checked['full_imported_kernel_invoked']
assert sha((out/'sources.zip').read_bytes())==checked['source_archive_sha256']
assert sha((out/'results.zip').read_bytes())==checked['results_archive_sha256']
assert read(out/'observation.json')['unit']['MainPID']=='0'
card=read(H/'C02_CONTROLLER_CARD.json')
breakdown=card['latest_source_check_breakdown']
assert breakdown['attempt']==n and not breakdown['failed_declarations']
review=read(H/'C02_preparation_drafts_2026-11-05/REVIEW.json')
patterns=[r'^theorem .*?(?=\s*:=\s*by\b)',r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',
    r'^(?:inductive |structure |abbrev ).*?(?=^inductive |^structure |^abbrev |^def |^theorem |^attribute |^section|^end |\Z)']
inventory=[]
with zipfile.ZipFile(out/'sources.zip') as archive,zipfile.ZipFile(H/'R11_public_component_1021/sources.zip') as baseline:
    for module in spec['new_modules']:
        data=archive.read('source/'+module+'.lean')
        text=data.decode()
        original=baseline.read('source/'+module+'.lean').decode()
        for pattern in patterns:
            assert re.findall(pattern,text,re.M|re.S)==re.findall(pattern,original,re.M|re.S)
        assert sha(data)==current['source_sha256'][module]
        inventory.append(dict(module=module,source_sha256=sha(data),physical_lines=len(text.splitlines()),
            entire_theorem_header_sha256=[sha(header.encode()) for header in re.findall(patterns[0],text,re.M|re.S)]))
with zipfile.ZipFile(out/'results.zip') as archive:
    types=index_type_blocks(archive.read('PublicTypes.log').decode())
concluding_types={name:types[name][0] for module in spec['new_modules'] for name in spec['theorem_names'][module]}
assert len(concluding_types)==33 and len(inventory)==11
assert all(name in concluding_types for name in review['targets'])
remaining=[
    'B3: execute full ready/resume,birth,metadata and installation using the actual prepared frame and preserved four-word Made bank;derive readiness from the original input.',
    'B4: actual protected accepted core/commit and both Option Frame dispatch branches.',
    'B5: remaining source-pinned controller/interpreter coverage and primitive comparison.',
    'C02-C/D/E: resident raw/base/limit loading,source construction/encoding/placement,reusable stream,one shared complete call,whole resident history and complete cost.',
    'C03-C10: graph-client binding,simultaneous allocated RAM including21fixed output words,expectation,remaining LexBFS,corrected ordinary BFS,final audits/CI/artifact/referee/submission.']
progress=dict(status='C02_B2_complete_finite_preparation_with_saved_Made_checked',delivery_obligation='C02.2',
    delivery_package='C02-B',delivery_subpackage='B2',check=n,new_statements=33,baseline_named_statements=1566,
    named_statements=1599,named_modules=399,closure_modules=1154,source_inventory=inventory,concluding_types=concluding_types,
    targets=review['targets'],source_sha256=sha((out/'sources.zip').read_bytes()),results_sha256=sha((out/'results.zip').read_bytes()),
    validation_sha256=sha((out/'validation.json').read_bytes()),all_33_headers_runtime_definitions_and_datatype_fields_preserved=True,
    actual_all_preparation_branches_and_stack_restore_composed=True,actual_dense_computed_guard_executed=True,
    dynamic_destination_and_supplied_capacity_not_decoded=True,all_four_reservation_read_CPU_effects_preserved=True,
    full_original_CPU_Option_and_canonical_fifteen_word_frame=True,actual_four_fixed_Made_save_assignments=True,
    saved_Made_representation_derived_from_actual_B1_Agreement=True,core_charge_overhead=84,wrapper_charge_overhead=88,
    extra_fixed_word_registers=4,total_fixed_output_words=21,present_is_static_terminal_branch_parameter=True,
    supply_premise_describes_current_register_word=True,
    ready_install_and_full_accepted_dispatch_verified=False,whole_resident_pipeline_calls_new_program=False,
    source_construction_and_encoded_placement_verified=False,complete_controller_source_host_cost_proved=False,
    graph_expected_time_proved=False,allocated_RAM_proved=False,full_imported_kernel_invoked=False,limits_changed=False,
    new_accepted_proof_credit=0,whole_paper_verified=False,remaining=remaining)
pp=H/f'R11_word_preparation_progress_{n}.json'
if pp.exists():
    assert read(pp)==progress
else:
    write(pp,progress)
(H/'R11_PUBLIC_WORD_PREPARATION.md').write_text('\n'.join([
    '# B2: complete finite frame preparation','',
    '`RAMPreparationProgram.correct_cost` executes the original normalization,all target and reservation '
    'tests including the computed dense test,dynamic operand loading,all four reservation reads,both frame returns '
    'and stack restoration on every exit. It preserves the original complete CPU and Option Frame with all15 '
    'canonical frame words. The selected core charge/bound is at most its original plus84.','',
    'Four explicit fixed-register assignments preserve Made presence,bits,salt and capacity across frame '
    'snapshots;the checked saved-agreement theorem derives their representation from the actual B1 producer '
    'agreement. The full wrapper charge/bound is original plus88. The21fixed output words are explicit;this '
    'is not a theorem bounding simultaneously allocated RAM. Discarding the unused reservation Context '
    'retains every original read and its CPU effect without decoding the value at runtime.','',
    f'[All33 exact types and immutable source/report hashes](R11_word_preparation_progress_{n}.json).','',
    '**B2 component acceptance only.** B3–B5 and C02-C/D/E remain. Present is a static producer-terminal '
    'branch/code parameter;the current supply-register premise comes from the producer. Actual resident '
    'loading,source construction/encoding/placement and full producer/preparation/ready/history substitution '
    'remain outstanding. Final fresh whole-source/imported-kernel acceptance remains C10. Both papers remain incomplete.','',
    *['- '+item for item in remaining],'']),encoding='utf-8')
card['preparation_development'].update(status='closed_component_source_types_axioms_final_audit_pending',exit_check=n,
    progress=pp.relative_to(ROOT).as_posix(),progress_sha256=sha(pp.read_bytes()))
card['accepted_component_statements']=sum(read(ROOT/row['progress'])['new_statements']
    for row in card.values() if isinstance(row,dict) and row.get('status','').startswith('closed_') and 'progress' in row)
card['next_concrete_endpoint']=remaining[0]+' Preserve B4/B5 and every C02-C/D/E/C03-C10 exit.'
card['C02_B_remaining_order']=remaining[:3]
breakdown['complete_target_accepted']=True
for row in breakdown['modules']:
    row['compilation_status']='accepted_component_source_types_axioms_final_audit_pending'
write(H/'C02_CONTROLLER_CARD.json',card)
hp=H/'PLANNING_HANDOFF.json'
handoff=read(hp)
handoff['preparation_progress']=dict(path=pp.relative_to(ROOT).as_posix(),sha256=sha(pp.read_bytes()))
handoff['next_action']=card['next_concrete_endpoint']
active_path=ROOT/handoff['active_proof_card']
active=read(active_path)
active.update(working_delivery_card='bfs/formal/completion_2026-10-11/C02_CONTROLLER_CARD.json',
    next_target_obligation='C02.2',next_action=card['next_concrete_endpoint'])
active['first_work']=[card['next_concrete_endpoint'],'Use B3-B5 from bfs/PROOF_ROUND_QUEUE.md;both papers remain incomplete.']
write(active_path,active)
write(hp,handoff)
sys.argv=[str(H/'update_completion_ledger.py')]
runpy.run_path(sys.argv[0],run_name='__main__')
print(json.dumps(dict(check=n,B2_complete_preparation_checked=True,complete_C02_B=False,whole_paper_verified=False)))
