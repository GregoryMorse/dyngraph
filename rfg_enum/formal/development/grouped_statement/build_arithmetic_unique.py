"""Prove the full equation-carrying record has one native value.

Canonicalize fields in dependency order, using pointwise equality for literal
equations and the previously proved total uniqueness for recursive programs.
The final proposition fields are equal by proof irrelevance, not an oracle.
"""
from pathlib import Path
import json

from build_arithmetic_theory import vertex_universe

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'arithmetic_theory'


def main():
    report = json.loads((OUT / 'PROTOTYPE.json').read_text())
    fields = report['scalar_fields']
    proof_names = ['proof_' + name for name in report['mathematical_claim_fields']]
    text = ('module\npublic import PublicationArithmeticWitness\n\n'
        '@[expose] public section\nnoncomputable section\n'
        'set_option maxHeartbeats 1000000\nset_option maxRecDepth 10000\n'
        'namespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n')
    stage = -1
    for row in fields:
        if row['stage'] != stage:
            if stage >= 0:
                text += '  rfl\n\n'
            stage = row['stage']
            indices = [r for r in fields if r['stage'] == stage]
            names = ['data_' + r['field'] for r in indices]
            if stage:
                names.insert(0, 'previous')
            type_name = 'PublicationArithmeticData' + str(stage + 1)
            text += ('theorem arithmetic_data_' + str(stage + 1) + '_unique (candidate : ' + type_name + ') :\n'
                '    candidate = native' + type_name + ' := by\n'
                '  rcases candidate with ⟨' + ', '.join(names) + '⟩\n')
            if stage:
                text += '  cases arithmetic_data_' + str(stage) + '_unique previous\n'
        data = 'data_' + row['field']
        if row['kind'] == 'equation':
            groups = row['binders']
            binders = vertex_universe(' '.join(group[0] for group in groups))
            args = row['arguments']
            value = '@' + row['name'] + (' ' + ' '.join(args) if args else '')
            equation_proof = row.get('equation_proof', 'rfl')
            canonical = '⟨' + value + ', ' + equation_proof + '⟩'
            if binders:
                canonical = '(fun ' + binders + ' => ' + canonical + ')'
            text += '  have fix_' + row['field'] + ' : @' + data + ' = ' + canonical + ' := by\n'
            if args:
                text += '    funext ' + ' '.join(args) + '\n'
            text += '    apply Subtype.ext\n'
            property = '(@' + data + (' ' + ' '.join(args) if args else '') + ').property'
            if equation_proof == 'rfl':
                text += '    exact ' + property + '\n'
            else:
                text += ('    exact ' + property + '.trans (show ' + value + ' = _ from ' +
                         equation_proof.replace('\n', '\n    ') + ').symm\n')
        else:
            if row['kind'] == 'specified_program':
                theorem = row['uniqueness']
                value = '@' + row['name']
            elif row['kind'] == 'gamma_program':
                theorem, value = 'gamma_program_equation_unique', 'gammaCompiler'
            elif row['kind'] == 'scc_program':
                theorem, value = 'scc_program_equations_unique', 'electionSCCPrograms'
            else:
                raise AssertionError(row)
            text += ('  have fix_' + row['field'] + ' : ' + data + ' = ⟨' + value + ', by\n'
                '      exact ' + data + '.property⟩ := by\n'
                '    apply Subtype.ext\n'
                '    exact ' + theorem + ' ' + data + '.val ' + data + '.property\n')
            # The native satisfaction proof, not the candidate's proof, is
            # required to give the right-hand value its dependent subtype.
            if row['kind'] == 'specified_program':
                from compose_kernel_ports import compose
                native = next(r['satisfaction'] for r in compose()['bindings']
                              if r['implementation'] == row['name'])
            elif row['kind'] == 'gamma_program':
                native = 'gamma_program_equation_native'
            else:
                native = 'scc_program_equations_native'
            text = text.replace('⟨' + value + ', by\n      exact ' + data + '.property⟩',
                                '⟨' + value + ', ' + native + '⟩')
        text += '  cases fix_' + row['field'] + '\n'
    text += ('  rfl\n\n'
        'theorem publication_arithmetic_unique (candidate : PublicationArithmetic) :\n'
        '    candidate = publicationArithmetic := by\n'
        '  rcases candidate with ⟨previous, ' + ', '.join(proof_names) + '⟩\n'
        '  cases arithmetic_data_' + str(report['data_stage_count']) + '_unique previous\n'
        '  rfl\n\n'
        'theorem publication_arithmetic_exists : Nonempty PublicationArithmetic :=\n'
        '  ⟨publicationArithmetic⟩\n\n'
        '#print axioms publication_arithmetic_unique\n'
        '#print axioms publication_arithmetic_exists\n'
        'end ReducibleFlow.Statement\n')
    path = OUT / 'PublicationArithmeticUnique.lean'
    path.write_bytes(text.encode())
    print(path.name, len(text.splitlines()), 'lines')


if __name__ == '__main__':
    main()
