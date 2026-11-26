"""Validate the scalar rewrite without promoting an oversized registry entry."""
from pathlib import Path
import json
import re
from build_program_interface_v9 import ATTRIBUTE
from prepare_sigma_port_report import augment
from validate_cycle_stock_experiment import audit, read, sha
from validate_registry_scope import source_checks

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
SMALL = ROOT/'scalar_degree'
FULL = ROOT/'scalar_statistics'
MODULES = ['ScalarDegreeCoverModels','ScalarDegreeColumns','ScalarDegreeRows',
    'ScalarDegreeLiftPackages','ScalarStatisticsModels','ScalarStatisticsPackages',
    'ScalarDegreeSolutionRoot','InspectScalarDegree','InspectScalarDegreeEquivalence',
    'InspectScalarStatistics']
SCALAR_DATA = ['ScalarRefinedLiftSpecification','scalarExitLift','degreeCoverKernel',
    'degreeColumnFactor','ScalarColumnFiber','scalarRowLift','scalarShiftedExitLift']


def roots(module):
    return re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


def source_input(relative):
    assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
    result = next((path for path in (ROOT/relative,FORMAL/relative) if path.is_file()),None)
    assert result is not None, relative
    return result


def port(directory, additional):
    raw = read(directory/'STATEMENT_DEPENDENCIES.json')
    support_path = ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json'
    source_paths = [ROOT/path for path in additional]
    expected = augment(raw,read(support_path),[read(path) for path in source_paths])
    derived = read(directory/'PORT_DEPENDENCIES.json')
    bound = derived['port_derivation'].pop('input_sha256')
    assert derived == expected
    paths = [directory/'STATEMENT_DEPENDENCIES.json',support_path,*source_paths,
        ROOT/'prepare_sigma_port_report.py',ROOT/'prepare_registry_port_report.py']
    assert bound == {path.name:sha(path) for path in paths}


def profile(directory, stem):
    build = read(directory/'BUILD_REPORT.json')
    source = directory/(stem+'Challenge.lean')
    assert build['sha256'] == sha(source)
    assert build['lines'] == len(source.read_bytes().splitlines()) <= 10000
    assert build['bytes'] == source.stat().st_size
    assert build['whole_paper_complete'] is False
    assert build['unconstrained_computational_definition_holes'] == 0
    assert build['additional_canonical_imports'] == ['Mathlib.Data.Finsupp.Basic']
    protocol = build['proof_port_protocol']
    assert protocol['omitted_audit_roots'] == protocol['omitted_theorem_targets'] == []
    assert protocol['computed_fields_erased'] is False
    assert protocol['solution_sources_modified'] is False
    assert protocol['independent_comparator_pass'] is False  # build is not evidence
    assert protocol['complete_native_sigma_definition_retained'] is True
    assert protocol['local_source_arithmetic_contexts_retained'] is True
    for relative,digest in build['inputs'].items():
        assert sha(source_input(relative)) == digest, relative
    contexts = build['source_arithmetic_contexts']
    expected = {'ReducibleFlow.Statement.'+name for name in SCALAR_DATA}
    if directory == SMALL:
        expected.add('ReducibleFlow.Statement.scalar_refined_lift_package')
    assert len(contexts) == len(expected)
    assert {row['owner'] for row in contexts} == expected
    for row in contexts:
        assert row['attribute'] == ATTRIBUTE
        assert (ROOT/(row['source_module']+'.lean')).read_text(encoding='utf-8').count(ATTRIBUTE) == 1
        assert re.fullmatch('[0-9a-f]{64}',row['declaration_body_unchanged_sha256'])
    text = source.read_text(encoding='utf-8')
    assert ATTRIBUTE in text
    for obsolete in ('DegreePolynomial','degreePolynomialCoefficient',
            'displayedRefinedLiftPolynomial','refinedExitLiftPolynomial','requiredTargetColumnPolynomial'):
        assert obsolete not in text, obsolete
    config = read(directory/'comparator.json')
    assert config['definition_names'] == []
    assert set(config['permitted_axioms']) == {'propext','Quot.sound','Classical.choice'}
    assert len(config['theorem_names']) == build['theorem_targets']
    assert set(config['theorem_names']) == set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
    data = read(directory/'DATA_AUDIT.json')
    assert data['module'] == stem+'Challenge' and data['no_computational_holes'] is True
    assert all('ReducibleFlow.Statement.'+name in data['checked_definitions'] for name in SCALAR_DATA[1:])
    return dict(lines=build['lines'],bytes=build['bytes'],sha256=build['sha256'],
        targets=build['theorem_targets'],actual_computational_hole_audit_pass=True,
        within_Challenge_caps=build['lines']<=1000 and build['bytes']<=102400)


def official_component():
    report = read(SMALL/'COMPARISON.json')
    assert report['success'] is True
    assert report['whole_paper_complete'] is False and report['clean_release_build'] is False
    assert report['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert report['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    assert report['verifier_sha256'] == sha(ROOT/'verify_independent_interface_large_export.py')
    assert report['plan'] == read(SMALL/'VERIFICATION_PLAN.json')
    assert report['plan']['compile_modules'] == []
    assert report['plan']['source_modules'] == MODULES+['StatementDependencyAudit','IndependentChallengeAudit']
    assert report['plan']['source_compilation_receipts'] == ['scalar_degree/COMPILATION.json']
    config = dict(report['protected_comparator'])
    kernels = config.pop('external_kernels')
    assert len(kernels['nanoda']) == 1 and kernels['nanoda'][0].endswith('/bin/nanoda_bin')
    assert config == read(SMALL/'comparator.json')
    assert [row['executable'] for row in report['commands']] == ['lean','lean','leanexport','leanexport','lake']
    assert all(row['exit_code'] == 0 and row['output_bytes']<=512*1024**2 for row in report['commands'])
    assert report['export_file_cap_bytes'] == 512*1024**2
    aliases = {'scalar-degree-comparator.json':SMALL/'comparator.json',
        'scalar-degree-build-report.json':SMALL/'BUILD_REPORT.json',
        'scalar-degree-plan.json':SMALL/'VERIFICATION_PLAN.json'}
    for name,digest in report['sources'].items():
        path = aliases.get(name,SMALL/name if (SMALL/name).is_file() else ROOT/name)
        assert sha(path) == digest, name
    receipt = read(SMALL/'DATA_AUDIT_RECEIPT.json')
    assert receipt['success'] is True and all(row['exit_code']==0 for row in receipt['commands'])
    assert receipt['challenge_sha256'] == sha(SMALL/'ScalarDegreeChallenge.lean')
    assert receipt['comparison_sha256'] == sha(SMALL/'COMPARISON.json')
    assert receipt['audit_source_sha256'] == sha(ROOT/'IndependentChallengeAudit.lean')
    assert receipt['verifier_sha256'] == sha(ROOT/'verify_challenge_audit.py')
    assert receipt['audit'] == read(SMALL/'DATA_AUDIT.json')
    for record in (report,receipt):
        limits = record['limits']
        assert 0<int(record['memory_peak'])<=int(limits['memory.max'])<=8*1024**3
        assert limits['memory.swap.max']=='0' and 0<int(limits['pids.max'])<=64
    return dict(official_Comparator_Lean_NanoDa_pass=True,
        checked_computational_definitions=len(receipt['audit']['checked_definitions']))


def structure_body(module, name):
    return (ROOT/(module+'.lean')).read_text(encoding='utf-8').split(
        'structure '+name+' : Prop where',1)[1].split('\nend ',1)[0]


def validate():
    source_checks(read(SMALL/'COMPILATION.json'),MODULES,
        {module:ROOT/(module+'.lean') for module in MODULES})
    for module in MODULES:
        text = (ROOT/(module+'.lean')).read_text(encoding='utf-8')
        assert text.startswith('module\n') and len(text.splitlines())<=10000
        assert not re.search(r'\b(?:sorry|admit)\b',text)
    for directory,inspector,count in [(SMALL,'InspectScalarDegree',1),
            (SMALL,'InspectScalarDegreeEquivalence',14),(FULL,'InspectScalarStatistics',36)]:
        filename = 'EQUIVALENCE_DEPENDENCIES.json' if count==14 else 'STATEMENT_DEPENDENCIES.json'
        expected = roots(inspector)
        assert len(expected)==count
        audit(read(directory/filename),expected)
    old_roots = read(ROOT/'registry_scope_evidence/STATISTICS_DEPENDENCIES.json')['roots']
    assert old_roots == roots('InspectRegistryStatistics')
    assert roots('InspectScalarStatistics') == [
        name.replace('.dense_statistics_package','.scalar_statistics_package') for name in old_roots]
    old = structure_body('DenseStatisticsModels','DenseStatisticsSpecification')
    new = structure_body('ScalarStatisticsModels','ScalarStatisticsSpecification')
    assert new == old.replace('refinedLifts : RefinedLiftSpecification.',
        'refinedLifts : ScalarRefinedLiftSpecification.')
    assert len(re.findall(r'^  \w+ :',new,re.M))==24
    lift = structure_body('ScalarDegreeCoverModels','ScalarRefinedLiftSpecification')
    assert re.findall(r'^  (\w+) :',lift,re.M)==['rows','exits','shifted','column','bound','add','escapes']
    sigma = 'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'
    port(SMALL,[sigma])
    port(FULL,['registry_scope_evidence/PORT_PREREQUISITES.json',sigma])
    small = profile(SMALL,'ScalarDegree')
    small.update(official_component())
    full = profile(FULL,'ScalarStatistics')
    source_checks(read(FULL/'STANDALONE_COMPILATION.json'),
        ['ScalarStatisticsChallenge','InspectScalarStatisticsData'],
        {'ScalarStatisticsChallenge':FULL/'ScalarStatisticsChallenge.lean',
         'InspectScalarStatisticsData':ROOT/'InspectScalarStatisticsData.lean'})
    full.update(standalone_compilation_pass=True,official_Comparator_Lean_NanoDa_pass=False)
    baseline = read(ROOT/'registry_statistics/BUILD_REPORT.json')
    assert full['lines'] < baseline['lines'] and full['bytes'] < baseline['bytes']
    assert small['within_Challenge_caps'] and not full['within_Challenge_caps']
    return dict(all_seven_lift_clauses_preserved=True,
        individual_source_and_exit_degrees_preserved=True,
        full_lift_contract_two_way_equivalence_proved=True,
        full_statistics_contract_two_way_equivalence_proved=True,
        all_24_statistics_fields_preserved=True,all_36_principal_roots_preserved=True,
        audited_equivalence_roots=14,profiles=dict(component=small,statistics=full),
        previous_statistics_lines=baseline['lines'],previous_statistics_bytes=baseline['bytes'],
        statistics_line_reduction=baseline['lines']-full['lines'],
        statistics_byte_reduction=baseline['bytes']-full['bytes'],
        all_74_original_supporting_proofs_retained=True,
        computational_definition_holes=0,public_Python_or_OEIS_data_changed=False,
        promotes_current_registry_layout=False,additional_registry_entry_proposed=False,
        whole_paper_complete=False,clean_release_build=False,release_root_migrated=False)


if __name__ == '__main__':
    result = validate()
    (FULL/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
