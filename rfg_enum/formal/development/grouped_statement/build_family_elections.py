"""Add the literal self-core family to the verified recurrence candidate.

The added data port is completely fixed by an explicit graph-family census,
with total satisfaction/uniqueness and all-label correctness proved natively.
Its pre-existing efficient DP stays in verified support as authorized.
"""
from pathlib import Path
import hashlib
import json

from build_let_elections import source_parser
from measure_signature_layout import layout
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'family_elections'
S = 'ReducibleFlow.Statement.'


def main():
    OUT.mkdir(exist_ok=True)
    original = ROOT / 'unified_elections/UnifiedElectionChallenge.lean'
    text = original.read_text(encoding='utf-8')
    parser = source_parser()
    structural = spans((ROOT / 'explicit_structural_ports/StructuralPortsChallenge.lean').read_text(encoding='utf-8'))
    prerequisite_names = ('deleteVertex', 'inside', 'DeletedSCC', 'ChildRegion', 'EntryHierarchy', 'HierarchyDescent')
    prerequisites = '\n\n'.join(layout(structural['ReducibleFlow.Formal.' + name][2].strip())
                                  for name in prerequisite_names)
    text = text.replace('end ReducibleFlow.Formal\n', prerequisites + '\n\nend ReducibleFlow.Formal\n', 1)
    models = parser((ROOT / 'SelfcoreFamilyModels.lean').read_text(encoding='utf-8'))
    declarations = []
    for name, declaration in models.items():
        value = declaration['text'].strip()
        if name == 'selfcoreCount':
            value = 'def selfcoreCount (n : Nat) : Nat := by sorry'
        declarations.append(layout(value))
    declarations.append('theorem selfcore_family_package : SelfcoreFamilySpecification := by sorry')
    text = text.replace('end ReducibleFlow.Statement\n',
                        '\n\n'.join(declarations) + '\n\nend ReducibleFlow.Statement\n', 1)
    (OUT / 'FamilyElectionChallenge.lean').write_bytes(text.encode())
    (OUT / 'FamilyElectionSolution.lean').write_bytes(b'module\npublic import SelfcoreFamilyPackages\n')
    config = json.loads((ROOT / 'unified_elections/comparator.json').read_text())
    config.update(challenge_module='FamilyElectionChallenge', solution_module='FamilyElectionSolution')
    config['theorem_names'].append(S + 'selfcore_family_package')
    config['definition_names'].append(S + 'selfcoreCount')
    (OUT / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    names = sorted(spans(text))
    for side, module in [('Challenge', 'FamilyElectionChallenge'), ('Native', 'SelfcoreFamilyPackages')]:
        inspector = ('module\npublic meta import DeclarationBinderAudit\n' +
            ('public meta import RegisteredChallengeAudit\n' if side == 'Challenge' else '') +
            'import all ' + module + '\nset_option maxHeartbeats 500000\n\n#audit_declaration_binders [\n' +
            ',\n'.join('  ' + name for name in names) +
            '\n] to "family_' + side.lower() + '_binders.json"\n')
        if side == 'Challenge':
            inspector += ('\n#audit_registered FamilyElectionChallenge using [\n' +
                ',\n'.join('  ' + name for name in config['definition_names']) +
                '\n] to "family_challenge_data.json"\n')
        (OUT / ('InspectFamily' + side + '.lean')).write_bytes(inspector.encode())
    report = dict(lines=len(text.splitlines()), bytes=len(text.encode()),
        sha256=hashlib.sha256(text.encode()).hexdigest(), original_principal_clauses=20,
        selfcore_literal_family_exposed=True,
        selfcore_offset_and_all_labels_exposed=True,
        selfcore_implementation_algorithm_in_verified_support=True,
        numerical_ports=7, standalone_pass=False, canonical_types_match=False,
        official_Comparator_pass=False, complete_family_crosswalk_reviewed=False,
        within_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        declaration_names=names, original_sha256=hashlib.sha256(original.read_bytes()).hexdigest())
    (OUT / 'BUILD_REPORT.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_caps')}, indent=2))


if __name__ == '__main__':
    main()
