"""Validate the concrete all-cutoff characterization without promoting a layout."""
from pathlib import Path
import json
import re
from validate_cycle_stock_experiment import audit, sha, read
from validate_registry_scope import source_checks
from prepare_sigma_port_report import augment, PREREQUISITES

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
EVIDENCE = ROOT/'stock_characterized'
CYCLE = ROOT/'characterized_cycle'
STRUCTURE = ROOT/'characterized_structure'
BATCHES = {
    'CAUSALITY_COMPILATION.json': ['CycleStockCausality'],
    'TREE_COMPILATION.json': ['CycleStockTreeContraction'],
    'MARKED_COMPILATION.json': ['CycleStockFixedPoints'],
    'COMPOSITION_COMPILATION.json': ['CycleStockRegularity','CycleStockComposition'],
    'CHARACTERIZATION_COMPILATION.json': ['CycleStockCharacterization'],
    'INTERFACE_COMPILATION.json': ['CharacterizedCycleModels','CharacterizedCyclePackages',
        'CharacterizedStructureModels','CharacterizedStructurePackages','InspectCycleStockCharacterization',
        'InspectCharacterizedStructure','InspectCharacterizedStructureEquivalence'],
    'CYCLE_AUDIT_COMPILATION.json': ['InspectCharacterizedCycle','CharacterizedCycleRoot'],
    'SIGMA_SOURCE_COMPILATION.json': ['InspectSigmaSourceProofs'],
}


def inspector_roots(module):
    return re.findall(r'ReducibleFlow\.Statement\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


def profile(directory, stem, data):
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
    assert protocol['native_sigma_completeness_statement_retained'] is True
    assert protocol['complete_native_sigma_definition_retained'] is True
    for relative, digest in build['inputs'].items():
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
        target = next((p for p in (ROOT/relative,FORMAL/relative) if p.is_file()), None)
        assert target is not None and sha(target) == digest, relative
    sigma = next(row for row in build['proof_port_repairs'] if row['owner'].endswith('.sigmaListing'))
    assert sigma['native_completeness_statement_retained'] is True
    assert sigma['complete_native_definition_retained'] is True
    assert sigma['source_proof_prerequisites_retained'] == PREREQUISITES
    assert sigma['original_sha256'] == sigma['repaired_sha256']
    config = read(directory/'comparator.json')
    assert config['definition_names'] == []
    assert set(config['theorem_names']) == set(build['named_proposition_targets']) | set(build['proposition_only_compiler_auxiliaries'])
    assert len(config['theorem_names']) == build['theorem_targets']
    assert set(PREREQUISITES) <= set(config['theorem_names'])
    assert set(config['permitted_axioms']) == {'propext','Quot.sound','Classical.choice'}
    assert data['module'] == stem+'Challenge' and data['no_computational_holes'] is True
    return dict(lines=build['lines'],bytes=build['bytes'],sha256=build['sha256'],
        targets=build['theorem_targets'],actual_data_hole_audit_pass=True,
        within_Challenge_caps=build['lines'] <= 1000 and build['bytes'] <= 102400)


def official_cycle():
    report = read(CYCLE/'COMPARISON.json')
    assert report['success'] is True
    assert report['whole_paper_complete'] is False and report['clean_release_build'] is False
    assert report['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert report['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    assert report['verifier_sha256'] == sha(ROOT/'verify_independent_interface_large_export.py')
    assert report['plan'] == read(CYCLE/'VERIFICATION_PLAN.json')
    protected = dict(report['protected_comparator'])
    assert protected.pop('external_kernels')['nanoda'][0].endswith('/bin/nanoda_bin')
    assert protected == read(CYCLE/'comparator.json')
    assert [row['executable'] for row in report['commands']] == \
        ['lean']*(len(report['plan']['compile_modules'])+2)+['leanexport','leanexport','lake']
    assert all(row['exit_code'] == 0 for row in report['commands'])
    assert report['export_file_cap_bytes'] == 512*1024**2
    assert 0<int(report['memory_peak'])<=int(report['limits']['memory.max'])<=8*1024**3
    assert report['limits']['memory.swap.max'] == '0' and int(report['limits']['pids.max'])<=64
    aliases = {'characterized-cycle-comparator.json':CYCLE/'comparator.json',
        'characterized-cycle-build-report.json':CYCLE/'BUILD_REPORT.json',
        'characterized-cycle-plan.json':CYCLE/'VERIFICATION_PLAN.json'}
    for filename, digest in report['sources'].items():
        path = aliases.get(filename, CYCLE/filename if (CYCLE/filename).is_file() else ROOT/filename)
        assert sha(path) == digest, filename
    receipt = read(CYCLE/'DATA_AUDIT_RECEIPT.json')
    assert receipt['success'] is True and all(row['exit_code'] == 0 for row in receipt['commands'])
    assert receipt['challenge_sha256'] == sha(CYCLE/'CharacterizedCycleChallenge.lean')
    assert receipt['comparison_sha256'] == sha(CYCLE/'COMPARISON.json')
    assert receipt['audit_source_sha256'] == sha(ROOT/'IndependentChallengeAudit.lean')
    assert receipt['verifier_sha256'] == sha(ROOT/'verify_challenge_audit.py')
    assert receipt['audit'] == read(CYCLE/'DATA_AUDIT.json')
    return receipt['audit']


def validate():
    for filename, modules in BATCHES.items():
        source_checks(read(EVIDENCE/filename), modules, {name:ROOT/(name+'.lean') for name in modules})
    support_roots = inspector_roots('InspectCycleStockCharacterization')
    assert len(support_roots) == 17
    audit(read(EVIDENCE/'SUPPORT_DEPENDENCIES.json'),support_roots)
    audit(read(EVIDENCE/'STATEMENT_DEPENDENCIES.json'),inspector_roots('InspectCharacterizedStructure'))
    audit(read(EVIDENCE/'EQUIVALENCE_DEPENDENCIES.json'),inspector_roots('InspectCharacterizedStructureEquivalence'))
    audit(read(CYCLE/'STATEMENT_DEPENDENCIES.json'),inspector_roots('InspectCharacterizedCycle'))
    audit(read(EVIDENCE/'SIGMA_PORT_DEPENDENCIES.json'),inspector_roots('InspectRegistrySigmaPortLaws'))
    sigma_source = read(EVIDENCE/'SIGMA_SOURCE_DEPENDENCIES.json')
    audit(sigma_source,PREREQUISITES)
    failure = read(EVIDENCE/'SIGMA_CERTIFICATE_COMPARISON_FAILURE.json')
    assert failure['success'] is False and failure['commands'][-1]['exit_code'] != 0
    assert failure['commands'][-1]['executable'] == 'lake'
    # The raw failed Comparator report remains failed, not relabeled as success.
    raw = read(EVIDENCE/'STATEMENT_DEPENDENCIES.json')
    derived = read(STRUCTURE/'PORT_DEPENDENCIES.json')
    hashes = derived['port_derivation'].pop('input_sha256')
    assert derived == augment(raw,read(ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json'),
        [read(ROOT/'stock_structure/PORT_DEPENDENCIES.json'),sigma_source])
    dependency_paths = {'STATEMENT_DEPENDENCIES.json':EVIDENCE/'STATEMENT_DEPENDENCIES.json',
        'SUPPORT_DEPENDENCIES.json':ROOT/'registry_scope_evidence/SUPPORT_DEPENDENCIES.json',
        'PORT_DEPENDENCIES.json':ROOT/'stock_structure/PORT_DEPENDENCIES.json',
        'SIGMA_SOURCE_DEPENDENCIES.json':EVIDENCE/'SIGMA_SOURCE_DEPENDENCIES.json',
        'prepare_registry_port_report.py':ROOT/'prepare_registry_port_report.py',
        'prepare_sigma_port_report.py':ROOT/'prepare_sigma_port_report.py'}
    assert set(hashes) == set(dependency_paths)
    for filename, digest in hashes.items():
        assert sha(dependency_paths[filename]) == digest
    def fields(module, name):
        body = (ROOT/(module+'.lean')).read_text(encoding='utf-8').split('structure '+name+' : Prop where',1)[1]
        return re.findall(r'^  (\w+) :',body,re.M)
    old = fields('CardinalStructureModels','CardinalStructureSpecification')
    new = fields('CharacterizedStructureModels','CharacterizedStructureSpecification')
    assert len(old) == 11 and old == new
    for modules in BATCHES.values():
        for module in modules:
            source = (ROOT/(module+'.lean')).read_text(encoding='utf-8')
            assert len(source.splitlines())<=10000 and source.startswith('module\n')
            assert not re.search(r'\b(sorry|admit)\b',source)
    profiles = {'cycle':profile(CYCLE,'CharacterizedCycle',official_cycle()),
        'structure':profile(STRUCTURE,'CharacterizedStructure',read(STRUCTURE/'DATA_AUDIT.json'))}
    source_checks(read(STRUCTURE/'STANDALONE_COMPILATION.json'),
        ['CharacterizedStructureChallenge','InspectCharacterizedStructureData',
         'RegistrySigmaPortLaws','InspectRegistrySigmaPortLaws'],
        {'CharacterizedStructureChallenge':STRUCTURE/'CharacterizedStructureChallenge.lean',
         'InspectCharacterizedStructureData':ROOT/'InspectCharacterizedStructureData.lean',
         'RegistrySigmaPortLaws':ROOT/'RegistrySigmaPortLaws.lean',
         'InspectRegistrySigmaPortLaws':ROOT/'InspectRegistrySigmaPortLaws.lean'})
    assert profiles['cycle']['within_Challenge_caps'] is True
    assert profiles['structure']['within_Challenge_caps'] is False
    profiles['cycle']['official_Comparator_Lean_NanoDa_pass'] = True
    profiles['structure']['official_Comparator_Lean_NanoDa_pass'] = False
    baseline = read(ROOT/'registry_structure/BUILD_REPORT.json')
    return dict(concrete_tree_marked_and_block_contractions_proved=True,
        positive_cycle_letter_invariant_proved=True,
        complete_nine_operand_unique_solution_at_every_cutoff_proved=True,
        all_cutoff_producer_characterization_proved=True,
        all_eleven_structural_fields_preserved=True,whole_structural_contract_equivalence_proved=True,
        supporting_roots=len(support_roots),computational_definition_holes=0,
        iteration_schedule_preserved_in_supporting_library=True,profiles=profiles,
        baseline_structural_lines=baseline['lines'],
        structural_line_increase=profiles['structure']['lines']-baseline['lines'],
        promotes_current_registry_layout=False,additional_registry_entry_proposed=False,
        whole_paper_complete=False,release_root_migrated=False)


if __name__ == '__main__':
    result = validate()
    (EVIDENCE/'VALIDATION.json').write_bytes((json.dumps(result,indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result,indent=2))
