"""Validate the authorized implementation boundary, not publication readiness.

The public mathematical contract and the separated implementation laws jointly
reconstruct the old contract. Neither this audit nor a standalone Lean compile
is an official independent Comparator/NanoDa pass for the oversized subject.
"""
from pathlib import Path
import json
import re
import build_implementation_boundary as boundary
from validate_cycle_stock_experiment import audit, read, sha
from validate_registry_scope import source_checks
from validate_standard_gamma import derived_port, profile

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT/'implementation_boundary'
FULL = ROOT/'mathematical_statistics'
MODULES = ['ImplementationBoundaryModels', 'ImplementationBoundarySupportModels',
    'ImplementationBoundaryPackages', 'InspectMathematicalStatistics',
    'InspectImplementationBoundarySupport']
LAWS = dict(layerSieve=['sourceRows'], plainTransfer=['recurrence','fuel','smaller'],
    refinedTransfer=['recurrence','fuel','smaller'], recursiveLevels=['fuel'],
    closedTowers=['fuel'])


def roots(module):
    return re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


def exact_partition():
    outputs, details = boundary.render()
    manifest = read(ROOT/'IMPLEMENTATION_BOUNDARY_BUILD.json')
    assert {name: row[4] for name,row in boundary.PARTITIONS.items()} == LAWS
    assert manifest['partitions'] == details and manifest['separated_laws'] == 9
    for filename,digest in manifest['inputs'].items():
        assert sha(ROOT/filename) == digest, filename
    for name,text in outputs.items():
        path = ROOT/(name+'.lean')
        assert path.read_bytes() == text.encode('utf-8'), name
        assert manifest['outputs'][path.name] == dict(sha256=sha(path), lines=len(text.splitlines()))
        assert text.startswith('module\n') and len(text.splitlines()) <= 10000
        assert not re.search(r'\b(?:sorry|admit)\b', text)
    for field,(module,old,new,support,moved,_) in boundary.PARTITIONS.items():
        original = boundary.fields(module,old)
        principal = boundary.fields('ImplementationBoundaryModels',new)
        helper = boundary.fields('ImplementationBoundarySupportModels',support)
        assert list(helper) == moved
        extra = {'initial','successor'} if field in boundary.ITERATION_FIELDS else set()
        assert extra <= principal.keys()
        assert (principal.keys()-extra) | helper.keys() == original.keys()
        assert not principal.keys() & helper.keys()
        for name,body in original.items():
            assert (helper if name in moved else principal)[name] == body, (field,name)
    before = boundary.fields('StandardStatisticsModels','StandardStatisticsSpecification')
    after = boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
    assert len(before) == len(after) == 24 and list(before) == list(after)
    for name,body in before.items():
        if name in boundary.PARTITIONS:
            _,old,new,_,_,_ = boundary.PARTITIONS[name]
            body = body.replace(old,new)
        assert after[name] == body, name
    proof = outputs['ImplementationBoundaryPackages']
    reconstruction = proof.split('theorem implementation_boundary_full',1)[1].split(
        'theorem mathematical_statistics_package',1)[0]
    assert 'standard_statistics_package' not in reconstruction
    assert 'MathematicalStatisticsSpecification.{u,v,w} ∧ StatisticsImplementationLaws.{u,v}' in reconstruction
    # Physical-size decrease is not the implementation-only cache callback law.
    assert {'recurrence','smaller','invalid','graph','named','root','orbit_positive','exact_division'} <= \
        boundary.fields('ImplementationBoundaryModels','MathematicalRecursiveSpecification').keys()
    assert {'recurrence','smaller','returned','core','rootDivisible'} <= \
        boundary.fields('ImplementationBoundaryModels','MathematicalClosedTowerSpecification').keys()


def validate():
    exact_partition()
    paths = {name: ROOT/(name+'.lean') for name in MODULES}
    source_checks(read(EVIDENCE/'COMPILATION.json'), MODULES, paths)
    failed = read(EVIDENCE/'INITIAL_COMPILATION_FAILURE.json')
    assert failed['success'] is False
    assert any(row.get('exit_code') != 0 for row in failed['checks'])
    assert failed['modules'] == MODULES
    expected = roots('InspectMathematicalStatistics')
    assert len(expected) == 36
    assert expected == [name.replace('.standard_statistics_package','.mathematical_statistics_package')
        for name in roots('InspectStandardStatistics')]
    audit(read(FULL/'STATEMENT_DEPENDENCIES.json'), expected)
    supporting = roots('InspectImplementationBoundarySupport')
    assert len(supporting) == 7
    assert supporting == ['ReducibleFlow.Statement.statistics_implementation_laws'] + [
        'ReducibleFlow.Statement.implementation_boundary_'+name for name in [*LAWS,'full']]
    audit(read(EVIDENCE/'SUPPORT_DEPENDENCIES.json'), supporting)
    derived_port(FULL, ['registry_scope_evidence/PORT_PREREQUISITES.json',
        'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'])
    result = profile(FULL,'MathematicalStatistics')
    source_checks(read(FULL/'STANDALONE_COMPILATION.json'),
        ['MathematicalStatisticsChallenge','InspectMathematicalStatisticsData'],
        dict(MathematicalStatisticsChallenge=FULL/'MathematicalStatisticsChallenge.lean',
            InspectMathematicalStatisticsData=ROOT/'InspectMathematicalStatisticsData.lean'))
    computed = set(read(FULL/'DATA_AUDIT.json')['checked_definitions'])
    required = ['populationTowerScalarStep','populationTowerScalarFuel','populationTowerScalarValue',
        'denseRefinedStep','denseRefinedFuel','denseRefinedValue','populationTowerLevelValue',
        'populationClosedTowerStep','populationClosedTowerW']
    assert {'ReducibleFlow.Statement.'+name for name in required} <= computed
    source = (FULL/'MathematicalStatisticsChallenge.lean').read_text(encoding='utf-8')
    assert 'LayerImplementationLaws' not in source and 'StatisticsImplementationLaws' not in source
    assert 'def populationTowerCheckedStep ' not in source
    for name in ('MathematicalPlainSpecification','MathematicalRefinedSpecification'):
        body = source.split('structure '+name+' : Prop where',1)[1].split('\n\n',1)[0]
        assert re.search(r'\binitial\s*:',body) and re.search(r'\bsuccessor\s*:',body)
    ledger = read(ROOT.parent.parent/'proof_map.json')
    assert len(ledger) == 74 and all(row['status'] == 'closed' for row in ledger.values())
    baseline = read(ROOT/'standard_statistics/BUILD_REPORT.json')
    assert result['lines'] < baseline['lines'] and result['bytes'] < baseline['bytes']
    result.update(standalone_compilation_pass=True, official_Comparator_Lean_NanoDa_pass=False)
    return dict(authorized_implementation_laws_separated=9, supporting_audit_roots=7,
        public_principal_roots=36, top_level_principal_subjects=24,
        original_contract_reconstructed_from_principal_and_support=True,
        principal_alone_claimed_equivalent_to_original=False,
        explicit_initial_and_successor_equations_added=4,
        physical_size_decrease_and_graph_counts_preserved=True,
        initial_failure_retained_as_failure=True, profile=result,
        previous_statistics_lines=baseline['lines'], previous_statistics_bytes=baseline['bytes'],
        statistics_line_reduction=baseline['lines']-result['lines'],
        statistics_byte_reduction=baseline['bytes']-result['bytes'],
        all_74_original_supporting_proofs_retained=True, original_model_sources_modified=False,
        public_programs_or_OEIS_data_changed=False, release_root_migrated=False,
        whole_paper_complete=False, clean_release_build=False,
        scope='Additional development boundary; prior 97-root support/principal partition is unchanged.')


if __name__ == '__main__':
    result = validate()
    (EVIDENCE/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
