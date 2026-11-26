"""Apply the author's explicit older-DP supporting-material decision.

Keep the first twelve statistics subjects literally unchanged. Split the
remaining twelve into a typed supporting contract and prove both directions
of reconstruction of the existing complete contract. No source proof, public
program or historical audit root is removed.
"""
from pathlib import Path
import hashlib
import json
import build_implementation_boundary as boundary

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'CoordinateStatisticsModels.lean'
PRINCIPAL = (
    'normalForm', 'someComponents', 'everyComponents', 'moments',
    'labeledElections', 'massRecurrence', 'massEvaluation',
    'twoProtectedRoots', 'gamma', 'determinant', 'someProducer', 'everyProducer',
)
SUPPORT = (
    'core', 'levels', 'dagTables', 'flatMaster', 'refinedLifts', 'focusOrbits',
    'layerSieve', 'plainTransfer', 'refinedTransfer', 'recursiveLevels',
    'physicalTowers', 'closedTowers',
)


def render():
    fields = boundary.fields('CoordinateStatisticsModels', 'CoordinateStatisticsSpecification')
    assert tuple(fields) == PRINCIPAL + SUPPORT
    header = (
        'module\npublic import CoordinateStatisticsModels\n\n'
        '@[expose] public section\nnamespace ReducibleFlow.Statement\n'
        'open ReducibleFlow.Formal\nuniverse u v w\n\n'
    )
    model = header + (
        '/-- Principal contraction, protected-root and election mathematics.\n'
        'The twelve clauses are unchanged from the complete contract. -/\n'
        'structure RecurrenceElectionSpecification : Prop where\n'
    ) + ''.join(fields[name] for name in PRINCIPAL)
    model += (
        '\n/-- Older core/layer/degree/tower DP contracts, retained in full as\n'
        'verified supporting mathematics by the author\'s explicit decision. -/\n'
        'structure LegacyDPStatisticsSpecification : Prop where\n'
    ) + ''.join(fields[name] for name in SUPPORT)
    model += '\nend ReducibleFlow.Statement\n'
    package = header.replace('public import CoordinateStatisticsModels',
        'public import AuthorScopeModels\npublic import CoordinateStatisticsPackages')
    package += (
        'theorem author_statistics_scope_iff :\n'
        '    CoordinateStatisticsSpecification.{u,v,w} ↔\n'
        '      RecurrenceElectionSpecification ∧ LegacyDPStatisticsSpecification.{u,v,w} := by\n'
        '  constructor\n  · intro h\n    constructor\n'
    )
    for names in (PRINCIPAL, SUPPORT):
        package += '    · exact {\n'
        package += ''.join(f'        {name} := h.{name}\n' for name in names)
        package += '      }\n'
    package += '  · rintro ⟨principal, support⟩\n    exact {\n'
    package += ''.join(f'      {name} := principal.{name}\n' for name in PRINCIPAL)
    package += ''.join(f'      {name} := support.{name}\n' for name in SUPPORT)
    package += '    }\n\n'
    package += (
        'theorem recurrence_election_package : RecurrenceElectionSpecification :=\n'
        '  (author_statistics_scope_iff.{0,0,0}.mp coordinate_statistics_package.{0,0,0}).1\n\n'
        'theorem legacy_dp_statistics_package : LegacyDPStatisticsSpecification.{u,v,w} :=\n'
        '  (author_statistics_scope_iff.mp coordinate_statistics_package).2\n\n'
        'end ReducibleFlow.Statement\n'
    )
    inspector = (
        'module\npublic meta import StatementDependencyAudit\n'
        'import all AuthorScopePackages\nset_option maxHeartbeats 0\n'
        '#audit_statement [\n'
        '  ReducibleFlow.Statement.recurrence_election_package,\n'
        '  ReducibleFlow.Statement.standard_gamma_block_determinant,\n'
        '  ReducibleFlow.Statement.gamma_partition_word_length,\n'
        '  ReducibleFlow.Statement.gamma_compiler_equation,\n'
        '  ReducibleFlow.Statement.gamma_partition_word_strictly_shorter,\n'
        '  ReducibleFlow.Statement.gamma_unit_census,\n'
        '  ReducibleFlow.Statement.gamma_empty_census,\n'
        '  ReducibleFlow.Statement.gamma_singleton_census,\n'
        '  ReducibleFlow.Formal.GraphIso.refl,\n'
        '  ReducibleFlow.Formal.GraphIso.symm,\n'
        '  ReducibleFlow.Formal.GraphIso.trans\n'
        '] to "author_recurrence_dependencies.json"\n'
        '#audit_statement [\n'
        '  ReducibleFlow.Statement.author_statistics_scope_iff,\n'
        '  ReducibleFlow.Statement.legacy_dp_statistics_package\n'
        '] to "author_scope_reconstruction.json"\n'
    )
    return {'AuthorScopeModels.lean': model, 'AuthorScopePackages.lean': package,
            'InspectAuthorScope.lean': inspector}


if __name__ == '__main__':
    outputs = render()
    for name, value in outputs.items():
        assert value.startswith('module\n') and len(value.splitlines()) <= 10000
        (ROOT / name).write_bytes(value.encode('utf-8'))
    report = {
        'authorization': '2026-11-06: Use the older DP algorithms as verified support.',
        'principal_fields_unchanged': list(PRINCIPAL),
        'supporting_fields_unchanged': list(SUPPORT),
        'all_24_fields_preserved': True,
        'original_proofs_or_programs_removed': False,
        'reconstruction_proved': False,
        'independent_entry_finished': False,
        'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        'outputs': {name: hashlib.sha256(value.encode()).hexdigest()
                    for name, value in outputs.items()},
    }
    (ROOT / 'AUTHOR_SCOPE_BUILD.json').write_bytes(
        (json.dumps(report, indent=2) + '\n').encode('utf-8'))
    print(json.dumps(report, indent=2))
