"""Source-bound audit of the actual combined principal development subject.

This is a remeasurement of the whole union, not subtraction of overlapping
component sizes and not official acceptance of an over-cap Challenge.
"""
from pathlib import Path
import json
from validate_cycle_stock_experiment import audit, read, sha
from validate_registry_scope import source_checks
from validate_standard_gamma import derived_port, profile
from validate_implementation_boundary import roots, validate as validate_boundary

ROOT = Path(__file__).resolve().parent
DIRECTORY = ROOT/'mathematical_principal'
RENAMED = {
    'ReducibleFlow.Statement.dense_statistics_package':
        'ReducibleFlow.Statement.mathematical_statistics_package',
    'ReducibleFlow.Statement.gamma_block_determinant':
        'ReducibleFlow.Statement.standard_gamma_block_determinant',
}


def validate():
    boundary = validate_boundary()
    modules = ['MathematicalPrincipalRoot','InspectMathematicalPrincipal']
    source_checks(read(DIRECTORY/'COMPILATION.json'), modules,
        {name: ROOT/(name+'.lean') for name in modules})
    before = roots('InspectRegistryPrincipal')
    after = roots('InspectMathematicalPrincipal')
    assert len(before) == len(after) == 41
    assert after == [RENAMED.get(name,name) for name in before]
    assert set(roots('InspectMathematicalStatistics')) <= set(after)
    audit(read(DIRECTORY/'STATEMENT_DEPENDENCIES.json'), after)
    derived_port(DIRECTORY, ['registry_scope_evidence/PORT_PREREQUISITES.json',
        'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'])
    actual = profile(DIRECTORY,'MathematicalPrincipal')
    source_checks(read(DIRECTORY/'STANDALONE_COMPILATION.json'),
        ['MathematicalPrincipalChallenge','InspectMathematicalPrincipalData'],
        dict(MathematicalPrincipalChallenge=DIRECTORY/'MathematicalPrincipalChallenge.lean',
            InspectMathematicalPrincipalData=ROOT/'InspectMathematicalPrincipalData.lean'))
    computed = set(read(DIRECTORY/'DATA_AUDIT.json')['checked_definitions'])
    prior_computed = set(read(ROOT/'mathematical_statistics/DATA_AUDIT.json')['checked_definitions'])
    # Compare literal source owners, not compiler-generated matcher names or
    # private module prefixes. The *entire* new generated closure, including
    # its own matchers, is independently checked by the actual no-hole audit.
    literal = set(read(ROOT/'mathematical_statistics/BUILD_REPORT.json')['declarations'])
    assert prior_computed & literal <= computed
    text = (DIRECTORY/'MathematicalPrincipalChallenge.lean').read_text(encoding='utf-8')
    for contract in ('RootedEnumerationSpecification','CardinalStructureSpecification',
        'MathematicalStatisticsSpecification'):
        assert 'structure '+contract+' : Prop where' in text, contract
    for root in ('rooted_enumeration_package','cardinal_structure_package','mathematical_statistics_package'):
        assert 'theorem '+root+' ' in text, root
    assert 'StatisticsImplementationLaws' not in text
    control = read(ROOT/'registry_principal/BUILD_REPORT.json')
    assert actual['lines'] < control['lines'] and actual['bytes'] < control['bytes']
    assert not actual['within_Challenge_caps']
    actual.update(standalone_compilation_pass=True, official_Comparator_Lean_NanoDa_pass=False)
    return dict(actual_combined_principal_union=True, shared_definitions_counted_once=True,
        all_41_prior_principal_roots_preserved_through_two_verified_name_replacements=True,
        all_24_statistics_subjects_preserved=True,
        implementation_boundary_validation_sha256=sha(ROOT/'implementation_boundary/VALIDATION.json'),
        all_74_original_supporting_proofs_retained=boundary['all_74_original_supporting_proofs_retained'],
        original_contract_reconstructed_from_principal_and_support=True,
        statistics_literal_computational_owners_preserved=True,
        compiler_matcher_names_not_assumed_stable_across_modules=True,
        profile=actual, previous_combined_lines=control['lines'], previous_combined_bytes=control['bytes'],
        actual_combined_line_reduction=control['lines']-actual['lines'],
        actual_combined_byte_reduction=control['bytes']-actual['bytes'],
        measurement_derived_by_subtracting_component_sizes=False,
        release_root_migrated=False, whole_paper_complete=False, clean_release_build=False,
        official_cap_bypass_attempted=False)


if __name__ == '__main__':
    result = validate()
    (DIRECTORY/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
