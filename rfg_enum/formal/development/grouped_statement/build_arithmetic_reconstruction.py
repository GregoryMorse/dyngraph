"""Reconstruct every original recurrence clause from the compact record.

This reconstruction uses record projections and intrinsic equations, never
the pre-existing recurrence package. The checked normal-form package is the
one principal clause moved to the rooted entry, not a dropped obligation.
"""
from pathlib import Path
import json

from build_let_elections import fields, source_parser
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'arithmetic_theory'
S = 'ReducibleFlow.Statement.'


def main():
    parser = source_parser()
    old = parser((ROOT / 'UnifiedRecurrenceModels.lean').read_text(encoding='utf-8'))
    principal = fields(old['UnifiedRecurrenceSpecification']['text'])[1]
    chunks = spans((ROOT / 'family_elections/FamilyElectionChallenge.lean').read_text(encoding='utf-8'))
    nested = {name: fields(value[2].strip())[1] for name, value in chunks.items()
              if name.startswith(S) and value[2].startswith('structure ') and
              name.endswith('Specification')}
    prototype = json.loads((OUT / 'PROTOTYPE.json').read_text())
    paths = {row['field']: 'publicationArithmetic.' +
             'arithmeticPrefix.' * (prototype['data_stage_count'] - row['stage']) + row['field']
             for row in prototype['scalar_fields']}
    intrinsic = {
        'massCount': paths['groupedHeaderMass'] + '.property',
        'terminalCount': paths['closedFanTotal'] + '.property',
        'twoCount': paths['closedTwoHeaderMass'] + '.property',
        'massKernel_exact': paths['groupedMassKernel'] + '.property',
        'producers_ordinary': paths['cOrdinaryPrimitive'] + '.property',
        'producers_integral': 'fun word => (' + paths['bareEveryWordFraction'] + '.property word).2',
    }
    text = ('module\npublic import PublicationArithmeticUnique\n'
        'public import RebalancedCompanionPackages\npublic import CoreScopeReconstruction\n\n@[expose] public section\n'
        'noncomputable section\nset_option maxHeartbeats 2000000\n'
        'set_option maxRecDepth 10000\nnamespace ReducibleFlow.Statement\n'
        'open ReducibleFlow.Formal\n\n'
        '/-- Literal reconstruction of all twenty original principal clauses. -/\n'
        'theorem publication_arithmetic_reconstructs\n'
        '    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic) :\n'
        '    UnifiedRecurrenceSpecification := by\n'
        '  cases publication_arithmetic_unique candidate\n'
        '  refine {\n')
    for name, statement in principal:
        if name == 'normalForm':
            text += '    normalForm := normal.normalForm\n'
        elif name == 'labeledElections':
            rows = nested[S + 'ElectionSpecification']
            names = ['h' + str(index) for index in range(len(rows))]
            text += ('    labeledElections := by\n      intro mode\n'
                '      obtain ⟨B, D, ' + ', '.join(names) + '⟩ := publicationArithmetic.claim_labeledElections mode\n'
                '      exact ⟨B, D, ⟨' + ', '.join(names) + '⟩⟩\n')
        elif S + statement.strip() in nested:
            text += '    ' + name + ' := {\n'
            for field, _ in nested[S + statement.strip()]:
                key = name + '_' + field
                proof = intrinsic.get(key, 'publicationArithmetic.claim_' + key)
                text += '      ' + field + ' := ' + proof + '\n'
            text += '    }\n'
        else:
            proof = intrinsic.get(name, 'publicationArithmetic.claim_' + name)
            text += '    ' + name + ' := ' + proof + '\n'
    text += ('  }\n\n'
        'theorem publication_arithmetic_original_contract\n'
        '    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic) :\n'
        '    RecurrenceCoreSpecification :=\n'
        '  unified_recurrence_specification_iff.mp\n'
        '    (publication_arithmetic_reconstructs normal candidate)\n\n'
        '/-- Compose the author-approved support split without invoking the old package. -/\n'
        'theorem publication_complete_statistics_scope.{u,v,w}\n'
        '    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic)\n'
        '    (fuel : RecurrenceFuelLaws) (support : LegacyDPStatisticsSpecification.{u,v,w}) :\n'
        '    CoordinateStatisticsSpecification.{u,v,w} :=\n'
        '  complete_core_scope_iff.mpr\n'
        '    ⟨⟨publication_arithmetic_original_contract normal candidate, fuel⟩, support⟩\n\n'
        '#print axioms publication_arithmetic_reconstructs\n'
        '#print axioms publication_arithmetic_original_contract\n'
        '#print axioms publication_complete_statistics_scope\n'
        'end ReducibleFlow.Statement\n')
    assert 'unified_recurrence_package' not in text
    assert 'recurrence_core_package' not in text
    (OUT / 'PublicationArithmeticReconstruction.lean').write_bytes(text.encode())
    print('Reconstruction:', len(principal), 'fields;', len(text.splitlines()), 'lines')


if __name__ == '__main__':
    main()
