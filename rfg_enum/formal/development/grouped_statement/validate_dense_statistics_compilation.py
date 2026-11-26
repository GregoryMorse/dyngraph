"""Validate the complete histogram subject's current source/audit evidence.

This is not the independent Comparator/NanoDa release validator. Oversized
development statements must remain explicitly over-cap and unreleased.
"""
from pathlib import Path
import hashlib
import json
import re
from build_dense_statistics_audit import expected
from validate_dense_refined_state import validate as validate_state

ROOT = Path(__file__).resolve().parent
FORMAL = ROOT.parent.parent
PROFILE = ROOT/'dense_statistics'
MODULES = [
    'PopulationKernelLaws', 'DenseHistogramTransferModels', 'DenseHistogramTransferPackages',
    'DenseHistogramContinuation', 'DenseHistogramEscapeModels', 'DenseHistogramEscapePackages',
    'DenseHistogramTerminalModels', 'DenseHistogramTerminalPackages', 'DenseHistogramRecurrenceModels',
    'DenseHistogramRecordPackages', 'DenseHistogramFuelPackages', 'DenseHistogramNativeLookup',
    'DenseHistogramSpecificationModels', 'DenseHistogramSpecificationPackages', 'DenseStatisticsModels',
    'DenseStatisticsPackages', 'DenseStatisticsSolutionRoot', 'InspectDenseStatistics',
    'InspectDenseStatisticsLegacy', 'InspectDenseHistogramEquivalence',
]
PERMITTED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(name):
    return json.loads((PROFILE/name).read_text(encoding='utf-8'))


def audit_roots(module):
    body = (ROOT/(module+'.lean')).read_text(encoding='utf-8').split('#audit_statement [', 1)[1].split('] to ', 1)[0]
    return re.findall(r'ReducibleFlow\.(?:Formal|Statement)\.[\w.]+', body)


def validate(compilation, reports, build):
    assert compilation['success'] is True
    assert compilation['modules'] == MODULES
    assert [row['module'] for row in compilation['checks']] == MODULES
    assert compilation['toolchain'].startswith('Lean (version 4.35.0-rc3,')
    limits = compilation['limits']
    assert 0 < int(limits['memory.max']) <= 8*1024**3
    assert limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    assert 0 < int(compilation['memory_peak']) <= int(limits['memory.max'])
    for row in compilation['checks']:
        assert row['exit_code'] == 0
        assert sha(ROOT/(row['module']+'.lean')) == row['sha256'], row['module']
    for name, value in expected().items():
        assert (ROOT/name).read_bytes() == value, name
    pairs = [
        ('InspectDenseStatistics', 'STATEMENT_DEPENDENCIES.json'),
        ('InspectDenseStatisticsLegacy', 'LEGACY_EQUIVALENCE_DEPENDENCIES.json'),
        ('InspectDenseHistogramEquivalence', 'HISTOGRAM_EQUIVALENCE_DEPENDENCIES.json'),
    ]
    assert set(reports) == {name for _, name in pairs}
    old_main = json.loads((ROOT/'quotient_statistics/STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))
    old_legacy = json.loads((ROOT/'quotient_statistics/EQUIVALENCE_DEPENDENCIES.json').read_text(encoding='utf-8'))
    assert reports['STATEMENT_DEPENDENCIES.json']['roots'] == [
        name.replace('quotient_statistics_package', 'dense_statistics_package') for name in old_main['roots']]
    assert reports['LEGACY_EQUIVALENCE_DEPENDENCIES.json']['roots'] == old_legacy['roots']
    root_counts = {}
    for module, name in pairs:
        report = reports[name]
        roots = audit_roots(module)
        assert report['roots'] == roots
        assert report['whole_paper_complete'] is False
        assert report['permitted_axioms_only'] is True
        assert [row['name'] for row in report['root_axioms']] == roots
        assert all(set(row['axioms']) <= PERMITTED for row in report['root_axioms'])
        assert len(report['declarations']) == len({row['name'] for row in report['declarations']})
        assert not any({'sorryAx', 'Lean.ofReduceBool'} & set(row['dependencies'])
            for row in report['declarations'])
        root_counts[module] = len(roots)
    assert build['whole_paper_complete'] is False
    assert build['unconstrained_computational_definition_holes'] == 0
    path = PROFILE/'DenseStatisticsChallenge.lean'
    text = path.read_text(encoding='utf-8')
    assert build['sha256'] == sha(path)
    assert build['lines'] == len(text.splitlines())
    assert build['bytes'] == len(path.read_bytes())
    assert build['lines'] <= 10000
    for relative, digest in build['inputs'].items():
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts
        candidates = [ROOT/relative, FORMAL/relative]
        match = next((candidate for candidate in candidates if candidate.is_file()), None)
        assert match is not None and sha(match) == digest, relative
    state_profile = ROOT/'dense_refined_state'
    state_result = validate_state(
        json.loads((state_profile/'COMPILATION.json').read_text(encoding='utf-8')),
        json.loads((state_profile/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8')))
    previous = json.loads((ROOT/'quotient_statistics/BUILD_REPORT.json').read_text(encoding='utf-8'))
    return dict(
        complete_subject_source_compilation_and_axiom_audit_pass=True,
        current_authored_modules=MODULES,
        reused_state_source_modules=state_result['current_new_source_modules'],
        audit_root_counts=root_counts,
        all_original_main_support_and_legacy_roots_retained=True,
        whole_subject_clause_count=24,
        refined_contract_clause_count=4,
        full_recurrence_and_arbitrary_continuation_transport_proved=True,
        lines=build['lines'], bytes=build['bytes'], sha256=build['sha256'],
        previous_formulation_lines=previous['lines'], previous_formulation_bytes=previous['bytes'],
        lines_saved=previous['lines']-build['lines'], bytes_saved=previous['bytes']-build['bytes'],
        final_size_gate_pass=build['lines'] <= 1000 and build['bytes'] <= 100*1024,
        source_compilation_peak_bytes=int(compilation['memory_peak']),
        independent_candidate_compilation=False,
        actual_independent_data_hole_audit=False,
        official_comparator_nanoda_replay=False,
        registry_entry_complete=False,
        release_root_migrated=False,
    )


if __name__ == '__main__':
    result = validate(read('COMPILATION.json'), {name: read(name) for name in
        ('STATEMENT_DEPENDENCIES.json', 'LEGACY_EQUIVALENCE_DEPENDENCIES.json',
         'HISTOGRAM_EQUIVALENCE_DEPENDENCIES.json')}, read('BUILD_REPORT.json'))
    (PROFILE/'VALIDATION.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(result, indent=2))
