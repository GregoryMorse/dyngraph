"""Regression controls for native-order parameter rendering."""
import unittest
from build_explicit_interface import first_binder, parameter_prefix, render_declaration


class ExplicitParameterControls(unittest.TestCase):
    def test_inductive_index_is_not_duplicated_as_parameter(self):
        self.assertEqual(first_binder('inductive T : {V : Type u} → V → Prop where\n', 'T'), 'V')

    def test_parameter_free_structure(self):
        self.assertIsNone(first_binder('structure T where\n  n : Nat\n', 'T'))

    def test_anonymous_source_instance(self):
        self.assertEqual(first_binder('def f [DecidableEq K] : List K → Nat := by\n', 'f'),
                         '@instance:DecidableEq')

    def test_primed_context_preserves_native_order(self):
        declaration = dict(kind='def', context="variable {L R L' R' : Type}",
            text='def f : R → Sum L R := Sum.inr\n')
        native = dict(parameters=[dict(name='L', type='Type', flavor='implicit'),
            dict(name='R', type='Type', flavor='implicit'),
            dict(name='x', type='R', flavor='explicit')])
        prefix = parameter_prefix(declaration, native, 'f')
        self.assertEqual([row['name'] for row in prefix], ['L', 'R'])

    def test_body_is_unchanged(self):
        declaration = dict(kind='def', context='variable {V : Type u}',
            text='def f (x : V) : V := x\n')
        native = dict(parameters=[dict(name='V', type='Type u', flavor='implicit'),
            dict(name='x', type='V', flavor='explicit')])
        rendered, count = render_declaration('ReducibleFlow.Formal.f', declaration, native, set())
        self.assertEqual(count, 1)
        self.assertTrue(rendered.endswith('(x : V) : V := x\n'))
        self.assertIn('{V : Type u}', rendered)

    def test_registered_body_only(self):
        declaration = dict(kind='def', context='', text='def f (n : Nat) : Nat := n+1\n')
        native = dict(parameters=[dict(name='n', type='Nat', flavor='explicit')])
        rendered, _ = render_declaration('ReducibleFlow.Formal.f', declaration, native,
                                         {'ReducibleFlow.Formal.f'})
        self.assertEqual(rendered, 'def f (n : Nat) : Nat := by sorry\n')


if __name__ == '__main__':
    unittest.main()
