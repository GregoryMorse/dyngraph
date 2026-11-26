"""Small deterministic controls for the explicit author scope and port rewrite."""
import unittest
import build_author_scope as scope
import build_implementation_boundary as fields
from build_linked_recurrence import replace_body, prepare


class ScopeControls(unittest.TestCase):
    def test_exact_partition_not_deletion(self):
        old = fields.fields('CoordinateStatisticsModels', 'CoordinateStatisticsSpecification')
        self.assertEqual(tuple(old), scope.PRINCIPAL + scope.SUPPORT)
        self.assertEqual(len(set(scope.PRINCIPAL + scope.SUPPORT)), 24)

    def test_generator_preserves_all_field_types(self):
        old = fields.fields('CoordinateStatisticsModels', 'CoordinateStatisticsSpecification')
        generated = scope.render()
        for body in old.values():
            self.assertIn(body, generated['AuthorScopeModels.lean'])
        proof = generated['AuthorScopePackages.lean']
        for name in old:
            owner = 'principal' if name in scope.PRINCIPAL else 'support'
            self.assertIn(f'{name} := {owner}.{name}', proof)

    def test_value_replacement_preserves_header_and_other_values(self):
        source = 'def cOrdinaryPrimitive (a : Nat) : Int :=\n  a+10\n\ndef other := 7\n'
        target = replace_body(source, 'ReducibleFlow.Statement.cOrdinaryPrimitive')
        self.assertEqual(target,
            'def cOrdinaryPrimitive (a : Nat) : Int := by sorry\n\ndef other := 7\n')

    def test_reject_absent_or_duplicate_port(self):
        for source in ('def other := 7\n\n',
                       'def cOrdinaryPrimitive := 7\n\ndef cOrdinaryPrimitive := 8\n\n'):
            with self.assertRaises(AssertionError):
                replace_body(source, 'ReducibleFlow.Statement.cOrdinaryPrimitive')

    def test_every_principal_root_preserved(self):
        report, ports = prepare()
        self.assertEqual(len(ports), 2)
        old = report['named_port_derivation']['principal_roots_preserved']
        self.assertTrue(set(old) <= set(report['roots']))
        self.assertEqual(len(report['roots']) - len(old), 4)


if __name__ == '__main__':
    unittest.main()
