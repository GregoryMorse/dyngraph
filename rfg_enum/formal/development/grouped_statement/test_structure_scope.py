"""Cheap local regression checks; these do not run Lean or prove fit."""
import unittest

import build_structure_scope as scope
from build_implementation_boundary import fields


class StructuralScopeTests(unittest.TestCase):
    def test_exact_authorized_partition(self):
        original = fields('CardinalStructureModels', 'CardinalStructureSpecification')
        self.assertEqual(len(original), 11)
        self.assertEqual(len(scope.PRINCIPAL), 8)
        self.assertEqual(set(scope.SUPPORT), {
            'rootedStructure', 'decoratedOrbitTransfer', 'finiteNetworkRecognition'})
        self.assertFalse(set(scope.PRINCIPAL) & set(scope.SUPPORT))
        self.assertEqual(set(original), set(scope.PRINCIPAL) | set(scope.SUPPORT))

    def test_field_types_are_verbatim(self):
        original = fields('CardinalStructureModels', 'CardinalStructureSpecification')
        text = scope.render()['PublicationStructureModels.lean']
        for value in original.values():
            self.assertEqual(text.count(value), 1)

    def test_reverse_proof_reconstructs_every_field(self):
        original = fields('CardinalStructureModels', 'CardinalStructureSpecification')
        text = scope.render()['PublicationStructurePackages.lean'].split('· rintro ⟨principal, support⟩')[1]
        for name in original:
            origin = 'support' if name in scope.SUPPORT else 'principal'
            self.assertIn(f'{name} := {origin}.{name}', text)
        self.assertNotIn('exact cardinal_structure_package', text)

    def test_all_counting_and_geometry_subjects_stay_principal(self):
        for name in ('everyRootGeometry', 'singleEntryAndReversal', 'edgeBoundAndWitnesses',
                     'ordinarySpecies', 'uniqueEntrySpecies', 'support',
                     'rootedCycleIndex', 'closedUnpointedCycleIndex'):
            self.assertIn(name, scope.PRINCIPAL)

    def test_native_sources_have_no_admissions(self):
        for name, text in scope.render().items():
            self.assertTrue(text.startswith('module\n'))
            self.assertLessEqual(len(text.splitlines()), 10000)
            self.assertNotRegex(text, r'\b(sorry|admit)\b')


if __name__ == '__main__':
    unittest.main()
