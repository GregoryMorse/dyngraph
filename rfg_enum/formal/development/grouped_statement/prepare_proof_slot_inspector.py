"""Prepare native proof-slot diagnostics without changing a candidate source."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def render():
    names = set()
    for profile in ('core', 'structure'):
        report = json.loads((ROOT / ('explicit_' + profile) / 'BUILD_REPORT.json').read_text())
        names.update(report['declarations'])
    text = ('module\npublic meta import ProofSlotReprint\n'
            'public meta import DeclarationBinderAudit\n'
            'import all GroupedKernelPort\nimport all PublicationStructurePackages\n'
            'open ReducibleFlow.Formal ReducibleFlow.Statement\n'
            'attribute [local instance 10] Classical.propDecidable\n'
            'universe u v w z\n'
            'set_option maxHeartbeats 0\n\n'
            '#reprint_proof_slots [\n' +
            ',\n'.join('  ' + name for name in sorted(names)) +
            '\n] to "proof_slot_reprints.json"\n\n'
            '#audit_declaration_binders [\n'
            '  ReducibleFlow.Statement.PublicationStructureSpecification,\n'
            '  ReducibleFlow.Statement.publication_structure_package\n'
            '] to "publication_structure_binders.json"\n')
    assert len(text.splitlines()) <= 10000
    return text


if __name__ == '__main__':
    text = render()
    (ROOT / 'InspectProofSlotReprint.lean').write_bytes(text.encode())
    print('Prepared native diagnostic for existing data definitions; no candidate changed.')
