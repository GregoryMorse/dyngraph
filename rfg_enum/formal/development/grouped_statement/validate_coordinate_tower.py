"""Source-bound validation of the complete coordinate-tower replacement.

Chart isomorphism, native proof/axiom audits, standalone data checks and final
official acceptance are separate gates. The final gate is still false.
"""
from pathlib import Path
import json
import re
import build_coordinate_tower as build
import build_implementation_boundary as boundary
from validate_cycle_stock_experiment import audit, read, sha
from validate_registry_scope import source_checks
from validate_standard_gamma import derived_port, profile
from validate_implementation_boundary import roots

ROOT=Path(__file__).resolve().parent
DIRECTORY=ROOT/'coordinate_principal'
FOUNDATIONS=['CoordinateTowerModels','CoordinateTowerBridges']
MAIN=['CoordinateTowerPopulationModels','CoordinateTowerPopulationPackages','CoordinateStatisticsModels',
    'CoordinateStatisticsPackages','CoordinatePrincipalRoot','InspectCoordinatePrincipal','InspectCoordinateSupport']


def validate():
    generated=read(ROOT/'COORDINATE_TOWER_BUILD.json')
    for name,text in build.render().items():
        path=ROOT/(name+'.lean')
        assert path.read_bytes()==text.encode('utf-8')
        assert generated['outputs'][path.name]==dict(sha256=sha(path),lines=len(text.splitlines()))
    for name,digest in generated['inputs'].items():
        assert sha(ROOT/name)==digest,name
    for filename,names in [('FOUNDATION_COMPILATION.json',FOUNDATIONS),('COMPILATION.json',MAIN)]:
        source_checks(read(DIRECTORY/filename),names,{name:ROOT/(name+'.lean') for name in names})
    old=boundary.fields('TowerPopulationModels','TowerPopulationSpecification')
    new=boundary.fields('CoordinateTowerPopulationModels','CoordinateTowerPopulationSpecification')
    assert len(old)==len(new)==5 and list(old)==list(new)
    assert new=={name:build.replace_names(body) for name,body in old.items()}
    previous=boundary.fields('ImplementationBoundaryModels','MathematicalStatisticsSpecification')
    current=boundary.fields('CoordinateStatisticsModels','CoordinateStatisticsSpecification')
    assert len(current)==len(previous)==24 and list(current)==list(previous)
    for name,body in previous.items():
        assert current[name]==(body.replace('TowerPopulationSpecification','CoordinateTowerPopulationSpecification')
            if name=='physicalTowers' else body)
    principal=roots('InspectCoordinatePrincipal')
    assert len(principal)==41
    assert principal==[name.replace('.mathematical_statistics_package','.coordinate_statistics_package')
        for name in roots('InspectMathematicalPrincipal')]
    audit(read(DIRECTORY/'STATEMENT_DEPENDENCIES.json'),principal)
    supporting=roots('InspectCoordinateSupport')
    assert len(supporting)==6
    audit(read(DIRECTORY/'SUPPORT_DEPENDENCIES.json'),supporting)
    derived_port(DIRECTORY,['registry_scope_evidence/PORT_PREREQUISITES.json',
        'stock_characterized/SIGMA_SOURCE_DEPENDENCIES.json'])
    measured=profile(DIRECTORY,'CoordinatePrincipal')
    source_checks(read(DIRECTORY/'STANDALONE_COMPILATION.json'),
        ['CoordinatePrincipalChallenge','InspectCoordinatePrincipalData'],
        dict(CoordinatePrincipalChallenge=DIRECTORY/'CoordinatePrincipalChallenge.lean',
            InspectCoordinatePrincipalData=ROOT/'InspectCoordinatePrincipalData.lean'))
    data=read(DIRECTORY/'DATA_AUDIT.json')
    expected={'ReducibleFlow.Statement.'+name for name in
        ('PhysicalTowerTree','physicalTowerSetoid','CoordinateTowerTrees','coordinateTowerGraph','coordinateTowerMass')}
    assert expected<=set(data['checked_definitions'])
    assert not any('MarkedTowerFinite' in name or 'markedTowerFinite' in name for name in data['checked_definitions'])
    text=(DIRECTORY/'CoordinatePrincipalChallenge.lean').read_text(encoding='utf-8')
    assert 'Quotient.lift (fun raw => markedTowerPhysicalTreeRelation raw.val)' in text
    assert 'MarkedTowerFinitePhysicalCodes' not in text and 'markedTowerFinitePhysicalCodesDecode' not in text
    for name in [*FOUNDATIONS,*MAIN,'InspectCoordinatePrincipalData']:
        source=(ROOT/(name+'.lean')).read_text(encoding='utf-8')
        assert source.startswith('module\n') and len(source.splitlines())<=10000
        assert not re.search(r'\b(?:sorry|admit)\b',source)
    proof=(ROOT/'CoordinateTowerPopulationPackages.lean').read_text(encoding='utf-8')
    assert 'tower_population_package' not in proof
    control=read(ROOT/'mathematical_principal/BUILD_REPORT.json')
    assert measured['lines']<control['lines'] and measured['bytes']<control['bytes']
    assert not measured['within_Challenge_caps']
    ledger=read(ROOT.parent.parent/'proof_map.json')
    assert len(ledger)==74 and all(row['status']=='closed' for row in ledger.values())
    measured.update(standalone_compilation_pass=True,official_Comparator_Lean_NanoDa_pass=False)
    return dict(graph_preserving_chart_bijection_proved=True,
        all_integer_weight_observations_and_cardinalities_transported=True,
        complete_five_clause_tower_contract_equivalence_proved=True,
        complete_24_field_statistics_contract_equivalence_proved=True,
        principal_roots_preserved=41,principal_package_name_changes=1,supporting_roots_audited=6,
        numerical_algorithms_recurrences_and_depth_bound_unchanged=True,
        bounded_chart_encoding_absent_from_Challenge_computed_closure=True,
        literal_graph_decoder_not_unspecified_choice=True,profile=measured,
        previous_combined_lines=control['lines'],previous_combined_bytes=control['bytes'],
        line_reduction=control['lines']-measured['lines'],byte_reduction=control['bytes']-measured['bytes'],
        complete_union_measured_shared_definitions_once=True,all_74_original_supporting_proofs_retained=True,
        accepted_helper_boundary_or_public_programs_changed=False,
        release_root_migrated=False,whole_paper_complete=False,clean_release_build=False)


if __name__=='__main__':
    result=validate()
    (DIRECTORY/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
