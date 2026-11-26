"""Generate strict source-module and native-type audits for the three entries."""
from pathlib import Path
import json
from rebalanced_source_inventory import source_declarations

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'rebalanced_companions'


def source_audits(subject, folder, module, solution, ports, additional):
    text = (folder / (module + '.lean')).read_text(encoding='utf-8')
    names = sorted(set(source_declarations(text)) | set(additional))
    for side, target in [('Challenge', module), ('Native', solution)]:
        contents = ('module\npublic meta import DeclarationBinderAudit\n'
            'public meta import RegisteredChallengeAudit\npublic meta import RegisteredRecordChallengeAudit\n'
            'public meta import ProofErasedStatementAudit\nimport all ' + target + '\n'
            'set_option maxHeartbeats 2000000\n\n'
            '#audit_declaration_binders [\n  ' + ',\n  '.join(names) +
            '\n] to "rebalanced_' + subject.lower() + '_' + side.lower() + '_types.json"\n')
        if side == 'Challenge':
            if subject in ('Structure', 'Arithmetic'):
                concrete = ['ReducibleFlow.Formal.' + name for name in
                            (('finListing', 'permutationOrbitSetoid', 'sigmaListing') if subject == 'Structure'
                             else ('finListing', 'permutationOrbitSetoid', 'sigmaListing', 'sccSetoid', 'graphFamilyPlainSetoid'))]
                contents += ('\n#audit_registered_records ' + module + ' using [\n  ' + ',\n  '.join(ports) +
                    '\n] records [\n  ' + ',\n  '.join(concrete) +
                    '\n] to "rebalanced_' + subject.lower() + '_data.json"\n')
            else:
                contents += ('\n#audit_registered ' + module + ' using [\n  ' + ',\n  '.join(ports) +
                    '\n] to "rebalanced_' + subject.lower() + '_data.json"\n')
        elif subject == 'Rooted':
            config = json.loads((OUT / 'rooted-comparator.json').read_text())
            contents += ('\n#audit_proof_erased [\n  ' + ',\n  '.join(config['theorem_names']) +
                '\n] to "rebalanced_rooted_native_axioms.json"\n')
        path = OUT / ('InspectRebalanced' + subject + side + '.lean')
        contents = contents.replace('\n  \n', '\n\n')
        path.write_bytes(contents.encode())
    return names


def main():
    report = {}
    for subject in ('Rooted', 'Structure'):
        config = json.loads((OUT / (subject.lower() + '-comparator.json')).read_text())
        report[subject] = source_audits(subject, OUT, config['challenge_module'],
            config['solution_module'], config['definition_names'], [])
    report['Arithmetic'] = source_audits('Arithmetic', ROOT / 'arithmetic_theory',
        'PublicationArithmeticChallenge', 'PublicationArithmeticSolution',
        ['ReducibleFlow.Statement.publicationArithmetic'] + ['ReducibleFlow.Formal.' + name
         for name in ('finListing', 'permutationOrbitSetoid', 'sigmaListing', 'sccSetoid', 'graphFamilyPlainSetoid')],
        ['ReducibleFlow.Statement.PublicationArithmetic',
         'ReducibleFlow.Statement.PublicationArithmetic.mk',
         'ReducibleFlow.Statement.ArithmeticCarrierSpecification.mk'] +
        ['ReducibleFlow.Statement.PublicationArithmeticData' + str(stage) + suffix
         for stage in range(1, 7) for suffix in ('', '.mk')])
    native = (ROOT / 'InspectStructuralDataPorts.lean').read_text(encoding='utf-8')
    native = native.replace('import all StructuralDataPackages', 'import all RebalancedStructureSolution')
    native = native.replace('``ReducibleFlow.Statement.publication_structure_package,',
        '``ReducibleFlow.Statement.selfcore_family_package,\n'
        '    ``ReducibleFlow.Statement.flat_strong_family_package,\n'
        '    ``ReducibleFlow.Statement.publication_structure_package,')
    native = native.replace('``ReducibleFlow.Statement.uee_setoid_output_unique⟩]',
        '``ReducibleFlow.Statement.uee_setoid_output_unique⟩,\n'
        '    ⟨``ReducibleFlow.Statement.selfcoreCount, ``ReducibleFlow.Statement.SelfcoreOutput,\n'
        '      ``ReducibleFlow.Statement.selfcore_output_native, ``ReducibleFlow.Statement.selfcore_output_unique⟩,\n'
        '    ⟨``ReducibleFlow.Statement.flatStrongNumber, ``ReducibleFlow.Statement.FlatStrongNumberOutput,\n'
        '      ``ReducibleFlow.Statement.flat_strong_family_package, ``ReducibleFlow.Statement.flat_strong_number_output_unique⟩]')
    native = native.replace('"structural_data_', '"rebalanced_structure_')
    native = native.replace('Eight independent', 'Ten independent')
    native = native.replace('set_option maxHeartbeats 0', 'set_option maxHeartbeats 2000000')
    assert 'SelfcoreOutput' in native
    (OUT / 'InspectRebalancedStructurePorts.lean').write_bytes(native.encode())
    (OUT / 'AUDIT_PLAN.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print({name: len(rows) for name, rows in report.items()})


if __name__ == '__main__':
    main()
