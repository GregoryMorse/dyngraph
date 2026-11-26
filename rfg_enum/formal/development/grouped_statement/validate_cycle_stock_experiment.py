"""Validate the full finite-stock experiment; do not promote a larger layout."""
from pathlib import Path
import hashlib
import json
import re
from prepare_registry_port_report import audit_ok, augment
from validate_registry_scope import source_checks

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
CYCLE = ROOT/'stock_cycle'
STRUCTURE = ROOT/'stock_structure'
MODULES = ['CycleStockModels', 'CycleStockObservation', 'CycleStockOperations', 'CycleStockProducer',
    'CycleStockSpecificationModels', 'CycleStockPackages', 'FiniteContraction', 'StockCycleSolutionRoot',
    'InspectCycleStock', 'InspectCycleStockEquivalence']


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def audit(report, roots):
    audit_ok(report)
    assert report['roots'] == roots
    assert all(not {'sorryAx','Lean.ofReduceBool'} & set(row['dependencies'])
        for row in report['declarations'])


def validate():
    source_checks(read(CYCLE/'COMPILATION.json'), MODULES,
        {name: ROOT/(name+'.lean') for name in MODULES})
    main = read(CYCLE/'STATEMENT_DEPENDENCIES.json')
    audit(main, ['ReducibleFlow.Statement.stock_cardinal_cycle_package'])
    support = read(CYCLE/'EQUIVALENCE_DEPENDENCIES.json')
    inspector = (ROOT/'InspectCycleStockEquivalence.lean').read_text(encoding='utf-8')
    expected = re.findall(r'ReducibleFlow\.Statement\.[\w.]+', inspector)
    audit(support, expected)
    assert len(expected) == 20
    assert 'ReducibleFlow.Statement.stock_operands_bridge' in expected
    assert 'ReducibleFlow.Statement.stock_equations_iff' in expected
    assert 'ReducibleFlow.Statement.stock_cardinal_cycle_iff' in expected
    assert 'ReducibleFlow.Statement.stock_eight_equations_not_unique' in expected
    for name in ('finite_picard_fixed', 'finite_picard_unique', 'finite_picard_stable'):
        assert 'ReducibleFlow.Statement.'+name in expected
    filtration_modules = ['CycleStockFiltration','InspectCycleStockFiltration']
    source_checks(read(CYCLE/'FILTRATION_COMPILATION.json'), filtration_modules,
        {name: ROOT/(name+'.lean') for name in filtration_modules})
    filtration_roots = re.findall(r'ReducibleFlow\.Statement\.[\w.]+',
        (ROOT/'InspectCycleStockFiltration.lean').read_text(encoding='utf-8'))
    audit(read(CYCLE/'FILTRATION_DEPENDENCIES.json'), filtration_roots)
    assert len(filtration_roots) == 8
    assert 'ReducibleFlow.Statement.stock_window_separated' in filtration_roots
    assert 'ReducibleFlow.Statement.stock_x_mul_contraction' in filtration_roots
    prefix = ['StockStructureModels','StockStructurePackages']
    source_checks(read(STRUCTURE/'MODELS_PASS_INSPECTOR_TIMEOUT_DIAGNOSTIC.json'), prefix,
        {name: ROOT/(name+'.lean') for name in prefix}, passed_prefix_only=True)
    modules = ['InspectStockStructure','InspectStockStructureEquivalence','StockCycleChallenge','InspectStockCycleData']
    paths = {name: ROOT/(name+'.lean') for name in modules}
    paths['StockCycleChallenge'] = CYCLE/'StockCycleChallenge.lean'
    source_checks(read(STRUCTURE/'AUDIT_COMPILATION.json'), modules, paths)
    audit(read(STRUCTURE/'STATEMENT_DEPENDENCIES.json'), [
        'ReducibleFlow.Statement.stock_structure_package', 'ReducibleFlow.Statement.bareBlockTerms',
        'ReducibleFlow.Statement.bareCompleteBlock'])
    audit(read(STRUCTURE/'EQUIVALENCE_DEPENDENCIES.json'), ['ReducibleFlow.Statement.stock_structure_specification_iff'])
    # Both complete subject records expose the same eleven field names.
    def fields(module, structure):
        body = (ROOT/(module+'.lean')).read_text(encoding='utf-8').split('structure '+structure+' : Prop where',1)[1]
        return re.findall(r'^  (\w+) :', body, re.M)
    old_fields = fields('CardinalStructureModels','CardinalStructureSpecification')
    new_fields = fields('StockStructureModels','StockStructureSpecification')
    assert len(old_fields) == 11 and old_fields == new_fields
    raw = read(STRUCTURE/'STATEMENT_DEPENDENCIES.json')
    derived = read(STRUCTURE/'PORT_DEPENDENCIES.json')
    declared_inputs = derived['port_derivation'].pop('input_sha256')
    assert derived == augment(raw, read(ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json'))
    for filename, digest in declared_inputs.items():
        path = (ROOT/filename if filename.endswith('.py') else
            STRUCTURE/filename if (STRUCTURE/filename).is_file() else ROOT/'registry_scope_evidence'/filename)
        assert sha(path) == digest
    profiles = {}
    for directory, stem in [(CYCLE,'StockCycle'),(STRUCTURE,'StockStructure')]:
        build = read(directory/'BUILD_REPORT.json')
        source = directory/(stem+'Challenge.lean')
        assert build['sha256'] == sha(source)
        assert build['lines'] == len(source.read_bytes().splitlines()) <= 10000
        assert build['bytes'] == source.stat().st_size
        assert build['whole_paper_complete'] is False
        assert build['unconstrained_computational_definition_holes'] == 0
        assert build['additional_canonical_imports'] == ['Mathlib.Data.Finsupp.Basic']
        config = read(directory/'comparator.json')
        assert config['definition_names'] == []
        assert set(config['theorem_names']) == set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
        for relative, digest in build['inputs'].items():
            assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
            target = next((p for p in (ROOT/relative,FORMAL/relative) if p.is_file()), None)
            assert target is not None and sha(target) == digest, relative
        data = read(directory/'INDEPENDENT_DATA_AUDIT.json')
        assert data['module'] == stem+'Challenge' and data['no_computational_holes'] is True
        profiles[directory.name] = dict(lines=build['lines'], bytes=build['bytes'], sha256=build['sha256'],
            within_Challenge_caps=build['lines'] <= 1000 and build['bytes'] <= 102400,
            actual_independent_data_hole_audit_pass=True, official_Comparator_Lean_NanoDa_pass=False)
    modules = ['StockStructureChallenge','InspectStockStructureData']
    source_checks(read(STRUCTURE/'STANDALONE_COMPILATION.json'), modules,
        {'StockStructureChallenge': STRUCTURE/'StockStructureChallenge.lean',
         'InspectStockStructureData': ROOT/'InspectStockStructureData.lean'})
    baseline = read(ROOT/'registry_structure/BUILD_REPORT.json')
    actual = profiles['stock_structure']
    assert actual['lines'] > baseline['lines']
    return dict(whole_nine_operand_all_observation_producer_bridge_pass=True,
        every_finite_tuple_eight_equation_equivalence_pass=True,
        complete_cardinal_contract_equivalence_pass=True,
        all_eleven_structural_fields_preserved=True,
        complete_structural_contract_equivalence_pass=True,
        audited_supporting_roots=len(expected), profiles=profiles,
        baseline_structural_lines=baseline['lines'], baseline_structural_bytes=baseline['bytes'],
        structural_line_increase=actual['lines']-baseline['lines'],
        structural_byte_increase=actual['bytes']-baseline['bytes'],
        promotes_current_registry_layout=False,
        proposed_eight_equation_whole_record_uniqueness_formally_refuted=True,
        actual_producer_product_already_fixed=True,
        concrete_bounded_cycle_fixed_point_uniqueness_proved=False,
        generic_finite_contraction_theorem_proved=True,
        concrete_degree_window_and_x_contraction_proved=True,
        filtration_supporting_roots=len(filtration_roots),
        characterized_data_holes_introduced=False, registry_entry_complete=False,
        whole_paper_complete=False, release_root_migrated=False)


if __name__ == '__main__':
    result = validate()
    (STRUCTURE/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
