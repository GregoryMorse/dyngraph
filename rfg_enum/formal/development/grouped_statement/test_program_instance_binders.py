"""Regression cases for exact proof-hole instance signatures; no Lean launch."""
import unittest
from program_instance_binders import preserve_finite_instance_parameters as restore


class InstanceBinderTests(unittest.TestCase):
    def test_inherited_finite_parameter(self):
        source = 'instance finiteFanBlocks (a b : V) : Finite (AnchoredBlock V a b) := by sorry\n'
        self.assertEqual(restore(source, 'variable {V : Type u} [Finite V]'),
            source.replace('finiteFanBlocks', 'finiteFanBlocks [Finite V]', 1))

    def test_existing_parameter_not_duplicated(self):
        source = 'instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry\n'
        self.assertEqual(restore(source, 'variable {V : Type u} [Finite V]'), source)

    def test_named_existing_parameter(self):
        source = 'instance finiteSomewhereGraphs [finite : Finite V] : Finite (SomewhereStrongGraph V) := by sorry\n'
        self.assertEqual(restore(source, 'variable {V : Type u} [Finite V]'), source)

    def test_multiple_inherited_carriers(self):
        source = 'instance productFinite (a : V) (b : W) : Finite (V × W) := by sorry\n'
        self.assertIn('productFinite [Finite V] [Finite W]',
            restore(source, 'variable {V W : Type u} [Finite V] [Finite W]'))

    def test_unmentioned_carrier_not_added(self):
        source = 'instance finiteUnit : Finite Unit := by sorry\n'
        self.assertEqual(restore(source, 'variable {V : Type u} [Finite V]'), source)

    def test_computational_definition_untouched(self):
        source = 'def points (V : Type u) : Nat := Nat.card V\n'
        self.assertEqual(restore(source, 'variable {V : Type u} [Finite V]'), source)

    def test_header_boundary_ignores_nested_colons(self):
        source = 'instance finiteFiber (f : V → Nat) : Finite {v : V // f v = 0} := by sorry\n'
        self.assertIn('finiteFiber [Finite V] (f : V → Nat)', restore(source, 'variable [Finite V]'))

    def test_missing_type_boundary_rejected(self):
        with self.assertRaises(ValueError):
            restore('instance malformed', 'variable [Finite V]')


if __name__ == '__main__':
    unittest.main()
