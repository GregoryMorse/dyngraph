"""Prepare source-bound official plans from current successful Lean audits.

No old receipt is relabeled and no missing native type or data audit is
accepted. Original passing subjects remain immutable while replacements
are checked with the official Comparator and both kernels.
"""
from pathlib import Path
import argparse
import hashlib
import json
from rebalanced_source_inventory import source_declarations

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / 'rebalanced_companions' / 'evidence'
OUT = ROOT / 'rebalanced_verification'
S, F = 'ReducibleFlow.Statement.', 'ReducibleFlow.Formal.'


def read(path):
    return json.loads(path.read_text(encoding='utf-8'))


def write(path, value):
    path.write_bytes((json.dumps(value, indent=2) + '\n').encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('subjects', nargs='*', default=['rooted', 'structure', 'arithmetic'])
    args = parser.parse_args()
    OUT.mkdir(exist_ok=True)
    profiles = {
        'rooted': ('rebalanced_companions', 'RebalancedRootedChallenge', 'RebalancedRootedSolution', None),
        'structure': ('rebalanced_companions', 'RebalancedStructureChallenge', 'RebalancedStructureSolution',
                      'rebalanced_structure_ports.json'),
        'arithmetic': ('arithmetic_theory', 'PublicationArithmeticChallenge', 'PublicationArithmeticSolution',
                       'arithmetic_record_port.json'),
    }
    common = ['SelfcoreFamilyModels', 'SelfcoreFamilyPackages', 'RebalancedCompanionPackages']
    for subject in args.subjects:
        folder, challenge, solution, binding = profiles[subject]
        data_path = EVIDENCE / ('rebalanced_' + subject + '_data.json')
        data = read(data_path)
        assert data['module'] == challenge and data['no_unregistered_computational_holes'] is True
        first = read(EVIDENCE / ('rebalanced_' + subject + '_native_types.json'))
        second = read(EVIDENCE / ('rebalanced_' + subject + '_challenge_types.json'))
        first = {row['name']: row for row in first['declarations']}
        second = {row['name']: row for row in second['declarations']}
        assert first.keys() == second.keys()
        for name in first:
            for key in ('canonical_type', 'universe_parameters'):
                assert first[name][key] == second[name][key], (subject, name, key)
        values = sorted(set(data['registered_complete_value_holes']) |
                        set(data.get('registered_concrete_records', [])))
        prefix = 'rebalanced-' + subject
        source_path = ROOT / folder / (challenge + '.lean')
        portable_slots = []
        if subject in ('rooted', 'structure'):
            selected = read(ROOT / folder / (subject + '-comparator.json'))['theorem_names']
        else:
            selected = [name for name, kind in source_declarations(
                source_path.read_text(encoding='utf-8')).items() if kind in ('theorem', 'instance')]
            # The finite-carrier instances are exported as theorem declarations
            # on both sides (checked directly in the current NDJSON exports).
            # Their complete statements are compared; their native proof
            # bodies remain in the unchanged kernel checks.
            generated = read(EVIDENCE / 'generated_proposition_support.json')['subjects'][subject]
            portable_slots = sorted(row['source'] for row in generated['mappings']
                if '._proof_' in row['source'] and not row['source'].startswith('_private.')
                and row['mode'] == 'literal_native_declaration'
                and row['native_declarations'] == [row['source']])
            kinds = read(EVIDENCE / 'PORTABLE_PROOF_SLOT_KINDS.json')
            assert len(kinds) == 2
            for exported in kinds:
                assert {row['name'] for row in exported['declarations']} == set(portable_slots)
                assert all(row['kind'] == 'thm' for row in exported['declarations'])
            # Portable theorem-kind proof dependencies are statement-compared
            # together. Kernel proof checking stays mandatory; recursors and
            # source-private declarations remain in verified support.
            selected += portable_slots
        selected = sorted(set(selected))
        if subject == 'arithmetic':
            assert S + 'arithmetic_carrier_package' in selected
        propositions = set(data['propositions'])
        assert set(selected) <= propositions
        roles = dict(
            authorization='2026-11-07: Yes—retain all generated propositions in verified support',
            all_propositions=sorted(propositions), registry_targets=selected,
            supporting_propositions=sorted(propositions - set(selected)),
            portable_proof_dependency_targets=portable_slots,
            data_audit_sha256=hashlib.sha256(data_path.read_bytes()).hexdigest(),
            no_principal_claim_removed=True,
            supporting_verification='Complete native permitted-axiom audit and solution-only kernel export; no source-private name is falsely used as a portable native target.')
        config = dict(challenge_module=challenge, solution_module=solution,
            theorem_names=selected, definition_names=values,
            permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'])
        path = ROOT / folder / (challenge + '.lean')
        source = path.read_bytes()
        build = dict(lines=len(source.splitlines()), bytes=len(source),
            sha256=hashlib.sha256(source).hexdigest(),
            unconstrained_computational_definition_holes=0,
            named_proposition_targets=config['theorem_names'],
            proposition_only_compiler_auxiliaries=[],
            theorem_targets=len(config['theorem_names']), whole_paper_complete=False)
        assert build['lines'] <= 1000 and build['bytes'] <= 102400
        modules = list(common)
        support = []
        if subject == 'arithmetic':
            modules += ['ElectionProgramPorts', 'PublicationArithmeticModels', 'PublicationArithmeticWitness',
                'PublicationArithmeticUnique', 'PublicationArithmeticReconstruction', 'PublicationArithmeticCertificate',
                'ArithmeticCarrierModels', 'ArithmeticCarrierPackages']
            support = [S + name for name in ('publication_arithmetic_unique',
                'publication_arithmetic_exists', 'publication_arithmetic_reconstructs',
                'publication_arithmetic_original_contract')]
        elif subject == 'structure':
            modules += ['FlatStrongFamilyModels', 'FlatStrongFamilyPackages']
            support = [S + 'selfcore_family_package', S + 'structural_data_constraints_iff']
        plan = dict(prefix=prefix, subject=subject, verification_runner='verify_rebalanced_interface.py',
            binding_report=binding, compile_modules=[challenge, solution],
            source_modules=sorted(set(modules + [challenge, solution])), support_roots=support,
            role_map=prefix + '-roles.json', generated_support_report='generated_proposition_support.json')
        write(OUT / (prefix + '-comparator.json'), config)
        write(OUT / (prefix + '-build-report.json'), build)
        write(OUT / (prefix + '-plan.json'), plan)
        write(OUT / (prefix + '-roles.json'), roles)
        print(subject, build['lines'], 'lines;', len(config['theorem_names']),
              'proposition targets;', len(values), 'specified data ports;', len(first), 'exact types')


if __name__ == '__main__':
    main()
