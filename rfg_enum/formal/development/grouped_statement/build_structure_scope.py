"""Apply the author's explicit three-group structural support decision.

Copy every field type verbatim and prove reconstruction in both directions.
The principal theorem retains every counting construction, SEM/RET/SESE,
the sharp edge witnesses and support theorem. No original proof is removed.
"""
from pathlib import Path
import hashlib
import json

from build_implementation_boundary import fields

ROOT = Path(__file__).resolve().parent
SUPPORT = ('rootedStructure', 'decoratedOrbitTransfer', 'finiteNetworkRecognition')
PRINCIPAL = ('everyRootGeometry', 'singleEntryAndReversal', 'edgeBoundAndWitnesses',
             'ordinarySpecies', 'uniqueEntrySpecies', 'support',
             'rootedCycleIndex', 'closedUnpointedCycleIndex')
AUTHORIZATION = ('2026-11-06: Yes—keep these three supporting groups fully verified. '
                 'Generic rooted closure/gluing, decorated-region transfer, and '
                 'generic finite-state recognition; all counting families remain principal.')


def render():
    original = fields('CardinalStructureModels', 'CardinalStructureSpecification')
    assert set(original) == set(PRINCIPAL) | set(SUPPORT)
    assert not set(PRINCIPAL) & set(SUPPORT)
    header = ('module\npublic import CardinalStructureModels\n\n'
              '@[expose] public section\nnoncomputable section\n'
              'namespace ReducibleFlow.Statement\nopen ReducibleFlow.Formal\n\n')
    model = header + (
        '/-- All principal structural and counting results. Only the three\n'
        'explicitly authorized supporting groups are presented separately. -/\n'
        'structure PublicationStructureSpecification : Prop where\n')
    model += ''.join(original[name] for name in PRINCIPAL)
    model += ('\n/-- Complete original auxiliary structural groups, still proved\n'
              'and audited rather than assumed by the public theorem. -/\n'
              'structure StructuralSupportingSpecification : Prop where\n')
    model += ''.join(original[name] for name in SUPPORT)
    model += '\nend ReducibleFlow.Statement\n'
    package = header.replace('public import CardinalStructureModels',
        'public import PublicationStructureModels\npublic import CardinalStructurePackages')
    package += (
        'theorem publication_structure_scope_iff : CardinalStructureSpecification ↔\n'
        '    PublicationStructureSpecification ∧ StructuralSupportingSpecification := by\n'
        '  constructor\n  · intro h\n    constructor\n')
    for names in (PRINCIPAL, SUPPORT):
        package += '    · exact {\n'
        package += ''.join(f'        {name} := h.{name}\n' for name in names)
        package += '      }\n'
    package += '  · rintro ⟨principal, support⟩\n    exact {\n'
    package += ''.join(f'      {name} := '
                      f'{"support" if name in SUPPORT else "principal"}.{name}\n'
                      for name in original)
    package += ('    }\n\n'
        'theorem publication_structure_package : PublicationStructureSpecification :=\n'
        '  (publication_structure_scope_iff.mp cardinal_structure_package).1\n\n'
        'theorem structural_supporting_package : StructuralSupportingSpecification :=\n'
        '  (publication_structure_scope_iff.mp cardinal_structure_package).2\n\n'
        'end ReducibleFlow.Statement\n')
    inspector = (
        'module\npublic meta import ProofErasedStatementAudit\n'
        'import all PublicationStructurePackages\nset_option maxHeartbeats 0\n\n'
        '#audit_proof_erased [\n'
        '  ReducibleFlow.Statement.publication_structure_package,\n'
        '  ReducibleFlow.Statement.bareBlockTerms,\n'
        '  ReducibleFlow.Statement.bareCompleteBlock\n'
        '] to "publication_structure_dependencies.json"\n\n'
        '#audit_proof_erased [\n'
        '  ReducibleFlow.Statement.publication_structure_scope_iff,\n'
        '  ReducibleFlow.Statement.structural_supporting_package\n'
        '] to "structural_supporting_scope.json"\n')
    return {'PublicationStructureModels.lean': model,
            'PublicationStructurePackages.lean': package,
            'InspectPublicationStructure.lean': inspector}


if __name__ == '__main__':
    outputs = render()
    for filename, text in outputs.items():
        assert text.startswith('module\n') and len(text.splitlines()) <= 10000
        (ROOT / filename).write_bytes(text.encode())
    result = dict(authorization=AUTHORIZATION,
        original_fields=list(fields('CardinalStructureModels', 'CardinalStructureSpecification')),
        principal_fields=list(PRINCIPAL), supporting_fields=list(SUPPORT),
        all_original_field_types_preserved=True, original_proofs_or_programs_removed=False,
        reconstruction_verified=False, independent_entry_finished=False,
        outputs={name: hashlib.sha256(text.encode()).hexdigest() for name, text in outputs.items()})
    (ROOT / 'STRUCTURE_SCOPE_BUILD.json').write_bytes((json.dumps(result, indent=2) + '\n').encode())
    print(json.dumps(result, indent=2))
