"""Validate development evidence without confusing it with release readiness."""
from pathlib import Path
import hashlib,json,re,sys
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root.parents[3]))
from rfg_enum.formal_source_layout import historical_comparison_source
report=json.loads((root/'CURRENT_COMPARATOR_REPORT.json').read_text())
kernel=json.loads((root/'CURRENT_KERNEL_REPORT.json').read_text())
coverage=json.loads((root/'INTERFACE_COVERAGE.json').read_text())
config=json.loads((root/'comparator.json').read_text())
constraints=json.loads((root/'CONSTRAINED_IMPLEMENTATIONS.json').read_text())
challenge=historical_comparison_source(root,'Challenge.lean',report['sources']['Challenge.lean']).decode('utf-8')
solution=(root/'Solution.lean').read_text(encoding='utf-8')
assert report['success'] and report.get('finished') and kernel['success'] and kernel.get('finished')
assert report.get('commands') and all(c.get('exit_code')==0 for c in report['commands'])
assert report['official_CLI'] and report['bundled_NanoDa_required'] and report['actual_Solution_module']
for local,remote in [('Challenge.lean','Challenge.lean'),('Solution.lean','Solution.lean'),('comparator.json','comparator.json'),
 ('CONSTRAINED_IMPLEMENTATIONS.json','CONSTRAINED_IMPLEMENTATIONS.json'),('ChallengeDataHoleCheck.lean','scripts/ChallengeDataHoleCheck.lean')]:
    historical_comparison_source(root,local,report['sources'][remote])
# Interface source hashes alone cannot detect a repaired imported proof.
# Bind this evidence to the exact current local mathematical library too.
package=root.parents[1]
assert (package/'PORT_MANIFEST.json').is_file()
for name,digest in report['fresh_dependency_hashes'].items():
    assert hashlib.sha256((package/(name+'.lean')).read_bytes()).hexdigest()==digest,name
for name,digest in kernel['source_hashes'].items():
    source=root/'Solution.lean' if name=='Solution' else package/(name+'.lean')
    assert hashlib.sha256(source.read_bytes()).hexdigest()==digest,name
theorems={'ReducibleFlow.Formal.'+n for n in re.findall(r'(?m)^theorem ([\w.]+)\b',challenge)}
support=json.loads((root/'UNREGISTERED_SUPPORT_THEOREMS.json').read_text())
selected=set(config['theorem_names'])
typing=support.get('compiler_generated_proposition_witnesses',[])
assert [r['name'] for r in typing]==['ReducibleFlow.Formal.FlatMarkedLabelFrame._proof_2']+[
    f'ReducibleFlow.Formal.SelfcoreLiteralMLevel._proof_{i}' for i in [2,4,6]]+[
    'ReducibleFlow.Formal.election_rmt_guarded_operator_ENTIRE_source_ZERO_length_row_empty._proof_2']
assert all(r['expected_kind']=='theorem' and r['schema_theorem'] in selected for r in typing)
guard=(root/'ChallengeDataHoleCheck.lean').read_text(encoding='utf-8')
assert '#audit_compiler_typing_witness' in guard and 'isDefEq actual.type schema.type' in guard
assert selected<=theorems|{r['name'] for r in typing}
assert theorems-selected==set(support['unregistered_support_theorems'])
assert [r['name'] for r in constraints['implementations']]==config['definition_names']
for row in constraints['implementations']:
    assert row['selected_constraints'] and set(row['selected_constraints'])<=selected,row['name']
assert constraints.get('unconstrained_counting_functions',[])==[]
assert re.findall(r'(?m)^public import (\S+)',challenge)==['Init.Data.Rat.Lemmas','Init.Data.List.Sort.Basic']
assert not re.search(r'\bsorry\b|sorryAx|Lean\.ofReduceBool|native_decide',solution)
actual=kernel['complete_actual_axiom_audit']
assert actual['unexpected_axioms']==0 and actual['semantic_proof_names']==9399 and actual['semantic_proof_names_missing']==0
reviewed=[r for r in coverage['rows'] if r['status']=='independently_exposed_and_reviewed']
assert len(coverage['rows'])==74 and len(reviewed)==74
for row in reviewed:assert set(row['compared_declarations'])<=selected,row['id']
pending=[r['id'] for r in coverage['rows'] if r['status']!='independently_exposed_and_reviewed']
assert not pending and coverage['all_principal_rows_exposed_in_development'] and not coverage['whole_paper_interface_complete']
size_ok=len(challenge.splitlines())<=1000 and len(challenge.encode('utf-8'))<=102400
assert coverage['publication_size']['eligible']==size_ok
print(json.dumps({'verified_development_rows':len(reviewed),'remaining_rows':pending,'selected_theorems':len(selected),
 'additional_unregistered_support_lemmas':len(theorems-selected),
 'constrained_implementations':len(config['definition_names']),'actual_audited_declarations':actual['observed'],
 'exact_current_library_modules':len(kernel['source_hashes']),
 'historical_kernel_and_comparator_input_hashes_pass':True,'challenge_lines':len(challenge.splitlines()),
 'challenge_bytes':len(challenge.encode('utf-8')),'submission_size_pass':size_ok,
 'comparison_evidence_is_for_reconstructed_flat_source':(root/'SOURCE_SPLIT.json').exists(),
 'split_wrapper_does_not_satisfy_the_independent_statement_gate':(root/'SOURCE_SPLIT.json').exists(),
 'whole_paper_interface_complete':False,'submission_performed':False},indent=2))
raise SystemExit(2)
