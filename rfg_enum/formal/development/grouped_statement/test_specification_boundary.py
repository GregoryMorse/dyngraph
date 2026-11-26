"""Reject circular, unconstrained or axiom-tainted named-value evidence."""
import copy
import unittest
from validate_specification_boundary import audit, bindings_ok


def fixture():
    def report(roots, names):
        return dict(permitted_axioms_only=True, roots=roots,
                    root_axioms=[dict(name=name, axioms=[]) for name in roots],
                    declarations=[dict(name=name) for name in names])
    return dict(principal_roots=['claim'],
                native_audit=report(['claim', 'value', 'satisfies', 'unique'], ['claim', 'value', 'spec']),
                bindings=[dict(implementation='value', specification='spec', satisfaction='satisfies',
                               uniqueness='unique', typed_satisfaction_and_uniqueness_checked=True,
                               implementation_type_dependencies=['Nat'],
                               specification_closure=report(['spec'], ['spec', 'step']))])


class SpecificationBoundaryTests(unittest.TestCase):
    def test_complete_independent_binding(self):
        self.assertEqual(bindings_ok(fixture()), 1)

    def test_rejects_implementation_hidden_in_specification(self):
        data = fixture()
        data['bindings'][0]['specification_closure']['declarations'].append(dict(name='value'))
        with self.assertRaises(AssertionError):
            bindings_ok(data)

    def test_rejects_unchecked_uniqueness_or_missing_proof(self):
        for field in ('typed_satisfaction_and_uniqueness_checked', 'uniqueness'):
            data = fixture()
            data['bindings'][0][field] = False if field.startswith('typed_') else 'missing'
            with self.assertRaises(AssertionError):
                bindings_ok(data)

    def test_rejects_unknown_axioms(self):
        data = fixture()
        data['native_audit']['root_axioms'][0]['axioms'] = ['sorryAx']
        with self.assertRaises(AssertionError):
            bindings_ok(data)

    def test_rejects_missing_principal_claim(self):
        data = fixture()
        data['principal_roots'].append('unverified')
        with self.assertRaises(AssertionError):
            bindings_ok(data)

    def test_rejects_duplicate_bindings_or_report_declarations(self):
        data = fixture()
        data['bindings'].append(copy.deepcopy(data['bindings'][0]))
        with self.assertRaises(AssertionError):
            bindings_ok(data)
        native = fixture()['native_audit']
        native['declarations'].append(dict(name='claim'))
        with self.assertRaises(AssertionError):
            audit(native)

    def test_rejects_circular_implementation_type(self):
        data = fixture()
        data['bindings'][0]['implementation_type_dependencies'].append('value')
        with self.assertRaises(AssertionError):
            bindings_ok(data)


if __name__ == '__main__':
    unittest.main()
