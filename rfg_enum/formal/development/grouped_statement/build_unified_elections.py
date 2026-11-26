"""Expose the exact unified mathematical contracts in a standalone candidate.

Every old principal clause has a proved reconstruction. The result still
needs its own size, canonical-type, data-hole, coverage and official gates.
Neither frozen passing entry nor the original baseline is changed.
"""
from pathlib import Path
import hashlib
import json

from build_let_elections import source_parser
from measure_signature_layout import layout
from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'unified_elections'
S = 'ReducibleFlow.Statement.'


def main():
    OUT.mkdir(exist_ok=True)
    original = ROOT / 'principal_core/PrincipalCoreChallenge.lean'
    text = original.read_text(encoding='utf-8')
    declarations = spans(text)
    parser = source_parser()
    election = parser((ROOT / 'UnifiedElectionModels.lean').read_text(encoding='utf-8'))
    determinant = parser((ROOT / 'UnifiedDeterminantModels.lean').read_text(encoding='utf-8'))
    core = parser((ROOT / 'UnifiedRecurrenceModels.lean').read_text(encoding='utf-8'))
    replaced = {
        S + 'StandardGammaDeterminantSpecification': determinant['UnifiedGammaDeterminantSpecification']['text'],
        S + 'RecurrenceCoreSpecification': core['UnifiedRecurrenceSpecification']['text'],
        S + 'recurrence_core_package':
            'theorem unified_recurrence_package : UnifiedRecurrenceSpecification := by sorry\n',
        S + 'bareEveryElectionNumerator': '\n\n'.join(election[name]['text'].strip() for name in election),
    }
    removed = {S + name for name in (
        'BareEveryElectionSpecification', 'CompiledSomeElectionSpecification',
        'compiledSomeElectionNumerator', 'bareEveryElectionFixed', 'compiledSomeElectionFixed')}
    for name, (begin, end, value) in sorted(declarations.items(), key=lambda row: row[1][0], reverse=True):
        if name in replaced or name in removed:
            text = text[:begin] + (replaced[name].rstrip() + '\n\n' if name in replaced else '') + text[end:]
    # Conventional 100-column parameter continuations undo the renderer's
    # unconditional signature break. Mathematical bodies/proposition lines
    # and blank separation between declarations are never joined or removed.
    for _, (begin, end, value) in sorted(spans(text).items(), key=lambda row: row[1][0], reverse=True):
        text = text[:begin] + layout(value) + text[end:]
    # The old proof-slot reprint used `OfNat.ofNat 0` as a source expression.
    # Its index was itself elaborated as an overloaded zero, introducing an
    # extra numeral application in this profile's kernel type. Use the
    # ordinary typed zero, matching the actual native declaration exactly.
    text = text.replace('OfNat.ofNat 0', '(0 : Nat)')
    target = OUT / 'UnifiedElectionChallenge.lean'
    target.write_bytes(text.encode())
    (OUT / 'UnifiedElectionSolution.lean').write_bytes(b'module\npublic import UnifiedRecurrencePackages\n')
    config = json.loads((ROOT / 'principal_core/comparator.json').read_text())
    config.update(challenge_module='UnifiedElectionChallenge', solution_module='UnifiedElectionSolution')
    config['theorem_names'] = [name if name != S + 'recurrence_core_package' else S + 'unified_recurrence_package'
                               for name in config['theorem_names']]
    (OUT / 'comparator.json').write_bytes((json.dumps(config, indent=2) + '\n').encode())
    names = sorted(spans(text))
    for side, module in [('Challenge', 'UnifiedElectionChallenge'), ('Native', 'UnifiedRecurrencePackages')]:
        inspector = ('module\npublic meta import DeclarationBinderAudit\n' +
            ('public meta import RegisteredChallengeAudit\n' if side == 'Challenge' else '') +
            'import all ' + module + '\nset_option maxHeartbeats 100000\n\n#audit_declaration_binders [\n' +
            ',\n'.join('  ' + name for name in names) +
            '\n] to "unified_' + side.lower() + '_binders.json"\n')
        if side == 'Challenge':
            inspector += ('\n#audit_registered UnifiedElectionChallenge using [\n' +
                ',\n'.join('  ' + name for name in config['definition_names']) +
                '\n] to "unified_challenge_data.json"\n')
        (OUT / ('InspectUnified' + side + '.lean')).write_bytes(inspector.encode())
    report = dict(lines=len(text.splitlines()), bytes=len(text.encode()),
        sha256=hashlib.sha256(text.encode()).hexdigest(), original_principal_clauses=20,
        complete_contract_reconstruction='ReducibleFlow.Statement.unified_recurrence_specification_iff',
        original_principal_roots_reconstructed=True,
        standalone_pass=False, canonical_types_match=False, strict_data_audit_pass=False,
        official_Comparator_pass=False, final_family_corollaries_added=False,
        signature_width=100, mathematical_body_or_proposition_lines_joined=False,
        within_caps=len(text.splitlines()) <= 1000 and len(text.encode()) <= 102400,
        declaration_names=names, original_sha256=hashlib.sha256(original.read_bytes()).hexdigest())
    (OUT / 'BUILD_REPORT.json').write_bytes((json.dumps(report, indent=2) + '\n').encode())
    print(json.dumps({key: report[key] for key in ('lines', 'bytes', 'within_caps')}, indent=2))


if __name__ == '__main__':
    main()
