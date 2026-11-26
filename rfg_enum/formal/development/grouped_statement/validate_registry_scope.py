"""Source-bound evidence for the authorized principal/support partition.

Native proof audit, standalone compilation/data audit, size compliance and
official independent acceptance are distinct gates. Failed diagnostic jobs
remain failed even when an unchanged passing prefix is reused explicitly.
"""
from pathlib import Path
import hashlib
import json
import registry_scope
from prepare_registry_port_report import audit_ok, augment

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
EVIDENCE = ROOT/'registry_scope_evidence'
MODULES = ['RegistryScopeSolutionRoot', 'InspectRegistryPrincipal', 'InspectRegistrySupport',
    'InspectRegistryRooted', 'InspectRegistryStructure', 'InspectRegistryStatistics']


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def limits_ok(receipt):
    assert receipt['toolchain'].startswith('Lean (version 4.35.0-rc3,')
    limits = receipt['limits']
    assert 0 < int(limits['memory.max']) <= 8*1024**3
    assert limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    assert 0 < int(receipt['memory_peak']) <= int(limits['memory.max'])


def source_checks(receipt, modules, paths, *, passed_prefix_only=False):
    limits_ok(receipt)
    if passed_prefix_only:
        assert receipt['success'] is False
        assert [row['module'] for row in receipt['checks'][:len(modules)]] == modules
        assert any(row['exit_code'] != 0 for row in receipt['checks'][len(modules):])
    else:
        assert receipt['success'] is True
        assert receipt['modules'] == modules
        assert [row['module'] for row in receipt['checks']] == modules
    for row in receipt['checks'][:len(modules)]:
        assert row['exit_code'] == 0
        assert row['sha256'] == sha(paths[row['module']]), row['module']


def rooted_independent():
    directory = ROOT/'registry_rooted'
    comparison = read(directory/'COMPARISON.json')
    assert comparison['success'] is True
    assert comparison['whole_paper_complete'] is False and comparison['clean_release_build'] is False
    assert comparison['cli_source_sha256'] == '55daf430e5adea38453b21798cbdf4cd099f66ec969494022a566a8ae098c00b'
    assert comparison['nanoda_sha256'] == '8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8'
    assert comparison['verifier_sha256'] == sha(ROOT/'verify_independent_interface_large_export.py')
    assert comparison['plan'] == read(directory/'VERIFICATION_PLAN.json')
    protected = dict(comparison['protected_comparator'])
    kernels = protected.pop('external_kernels')
    assert len(kernels['nanoda']) == 1 and kernels['nanoda'][0].endswith('/bin/nanoda_bin')
    assert protected == read(directory/'comparator.json')
    expected_commands = ['lean']*(len(comparison['plan']['compile_modules'])+2)+['leanexport','leanexport','lake']
    assert [row['executable'] for row in comparison['commands']] == expected_commands
    assert all(row['exit_code'] == 0 for row in comparison['commands'])
    assert comparison['export_file_cap_bytes'] == 512*1024**2
    assert all(row['output_bytes'] <= 512*1024**2 for row in comparison['commands'])
    for filename, digest in comparison['sources'].items():
        local = {'registry-rooted-plan.json': directory/'VERIFICATION_PLAN.json',
            'registry-rooted-comparator.json': directory/'comparator.json',
            'registry-rooted-build-report.json': directory/'BUILD_REPORT.json'}.get(filename)
        if local is None:
            local = directory/filename if (directory/filename).is_file() else ROOT/filename
        assert sha(local) == digest, filename
    receipt = read(directory/'DATA_AUDIT_RECEIPT.json')
    assert receipt['success'] is True
    assert receipt['comparison_sha256'] == sha(directory/'COMPARISON.json')
    assert receipt['challenge_sha256'] == sha(directory/'RegistryRootedChallenge.lean')
    assert receipt['audit_source_sha256'] == sha(ROOT/'IndependentChallengeAudit.lean')
    assert receipt['verifier_sha256'] == sha(ROOT/'verify_challenge_audit.py')
    assert all(row['exit_code'] == 0 for row in receipt['commands'])
    assert receipt['audit'] == read(directory/'DATA_AUDIT.json')
    assert receipt['audit']['module'] == 'RegistryRootedChallenge'
    assert receipt['audit']['no_computational_holes'] is True
    laws = read(directory/'PROOF_PORT_LAWS.json')
    audit_ok(laws)
    assert laws['roots'] == ['ReducibleFlow.Statement.proof_port_listing_irrelevance',
        'ReducibleFlow.Statement.proof_port_cycle_successor']
    for report in (comparison, receipt):
        assert 0 < int(report['limits']['memory.max']) <= 8*1024**3
        assert report['limits']['memory.swap.max'] == '0'
        assert 0 < int(report['limits']['pids.max']) <= 64
        assert 0 < int(report['memory_peak']) <= int(report['limits']['memory.max'])
    return dict(standalone_compilation_and_actual_data_audit_pass=True,
        official_comparator_Lean_NanoDa_pass=True, theorem_targets=len(protected['theorem_names']),
        checked_computational_definitions=len(receipt['audit']['checked_definitions']),
        peak_bytes=max(int(comparison['memory_peak']), int(receipt['memory_peak'])))


def validate():
    for name, value in registry_scope.expected().items():
        assert (ROOT/name).read_bytes() == value, name
    plan = read(ROOT/'REGISTRY_SCOPE_PLAN.json')
    compilation = read(EVIDENCE/'COMPILATION.json')
    source_checks(compilation, MODULES, {name: ROOT/(name+'.lean') for name in MODULES})
    reports = {name: read(EVIDENCE/(name.upper()+'_DEPENDENCIES.json'))
        for name in ['principal', 'support', 'rooted', 'structure', 'statistics']}
    for name, report in reports.items():
        audit_ok(report)
        expected = (plan['principal_union_roots'] if name == 'principal' else
            plan['supporting_union_roots'] if name == 'support' else plan['entries'][name]['principal_roots'])
        assert report['roots'] == expected, name
    old = set(registry_scope.ordered_union(e['original_roots'] for e in plan['entries'].values()))
    assert old == set(reports['principal']['roots']) | set(reports['support']['roots'])
    prerequisites = read(EVIDENCE/'PORT_PREREQUISITES.json')
    audit_ok(prerequisites)
    source_checks(read(EVIDENCE/'PORT_PREREQUISITES_COMPILATION.json'), ['InspectRegistryPortPrerequisites'],
        {'InspectRegistryPortPrerequisites': ROOT/'InspectRegistryPortPrerequisites.lean'})
    profiles = {}
    for name in ('rooted', 'structure', 'statistics', 'principal'):
        directory = ROOT/('registry_'+name)
        module = 'Registry'+name.title()+'Challenge'
        build = read(directory/'BUILD_REPORT.json')
        source = directory/(module+'.lean')
        assert build['sha256'] == sha(source)
        assert build['lines'] == len(source.read_bytes().splitlines()) <= 10000
        assert build['bytes'] == source.stat().st_size
        assert build['whole_paper_complete'] is False
        assert build['unconstrained_computational_definition_holes'] == 0
        for relative, digest in build['inputs'].items():
            assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
            target = next((path for path in (ROOT/relative, FORMAL/relative) if path.is_file()), None)
            assert target is not None and sha(target) == digest, relative
        if name != 'rooted':
            derived = read(EVIDENCE/(name.upper()+'_PORT_DEPENDENCIES.json'))
            extra = [prerequisites] if name in {'statistics', 'principal'} else []
            expected = augment(reports[name], reports['support'], extra)
            actual = dict(derived)
            inputs = actual['port_derivation'].pop('input_sha256')
            assert actual == expected
            for filename, digest in inputs.items():
                target = ROOT/filename if filename.endswith('.py') else EVIDENCE/filename
                assert sha(target) == digest, filename
        profiles[name] = dict(lines=build['lines'], bytes=build['bytes'], sha256=build['sha256'],
            within_final_caps=build['lines'] <= 1000 and build['bytes'] <= 102400,
            principal_root_count=len(reports[name]['roots']), registry_entry_complete=False)
    # Exact matching module/source hashes, not an assertion that the failed
    # mixed diagnostic batch somehow passed in full.
    structure = read(EVIDENCE/'STRUCTURE_PASS_STATISTICS_FAIL_DIAGNOSTIC.json')
    source_checks(structure, ['RegistryStructureChallenge', 'InspectRegistryStructureData'],
        {'RegistryStructureChallenge': ROOT/'registry_structure/RegistryStructureChallenge.lean',
         'InspectRegistryStructureData': ROOT/'InspectRegistryStructureData.lean'}, passed_prefix_only=True)
    names = ['RegistryStatisticsChallenge', 'InspectRegistryStatisticsData',
        'RegistryPrincipalChallenge', 'InspectRegistryPrincipalData']
    paths = {name: ROOT/(name+'.lean') for name in names}
    paths.update(RegistryStatisticsChallenge=ROOT/'registry_statistics/RegistryStatisticsChallenge.lean',
        RegistryPrincipalChallenge=ROOT/'registry_principal/RegistryPrincipalChallenge.lean')
    source_checks(read(EVIDENCE/'STATISTICS_PRINCIPAL_COMPILATION.json'), names, paths)
    for name in ('structure', 'statistics', 'principal'):
        data = read(EVIDENCE/(name.upper()+'_DATA_AUDIT.json'))
        assert data['module'] == 'Registry'+name.title()+'Challenge'
        assert data['no_computational_holes'] is True
        profiles[name]['standalone_compilation_and_actual_data_audit_pass'] = True
        profiles[name]['official_comparator_Lean_NanoDa_pass'] = False
    profiles['structure']['reused_passing_prefix_of_failed_diagnostic'] = True
    profiles['rooted'].update(rooted_independent())
    return dict(original_distinct_roots=len(old), principal_roots=len(plan['principal_union_roots']),
        supporting_roots=len(plan['supporting_union_roots']), omitted_original_roots=[],
        complete_principal_and_supporting_native_axiom_audit_pass=True,
        source_audit_peak_bytes=int(compilation['memory_peak']),
        profiles=profiles, registry_entry_complete=False, whole_paper_complete=False,
        release_root_migrated=False, failed_mixed_diagnostic_batch_success=False)


if __name__ == '__main__':
    result = validate()
    (EVIDENCE/'VALIDATION.json').write_bytes((json.dumps(result, indent=2)+'\n').encode('utf-8'))
    print(json.dumps(result, indent=2))
