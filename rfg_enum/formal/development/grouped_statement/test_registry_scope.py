"""The approved helper split must preserve the entire established root set."""
import json
from pathlib import Path
import unittest
import registry_scope as scope


class RegistryScopeTests(unittest.TestCase):
    def setUp(self):
        self.outputs = scope.expected()
        self.plan = json.loads(self.outputs['REGISTRY_SCOPE_PLAN.json'])

    def test_partition_is_exact_for_every_subject(self):
        for entry in self.plan['entries'].values():
            old = set(entry['original_roots'])
            main = set(entry['principal_roots'])
            helpers = set(entry['supporting_roots'])
            self.assertFalse(main & helpers)
            self.assertEqual(old, main | helpers)
        old_union = set(scope.ordered_union(e['original_roots'] for e in self.plan['entries'].values()))
        self.assertEqual(old_union, set(self.plan['principal_union_roots']) | set(self.plan['supporting_union_roots']))
        self.assertEqual(self.plan['omitted_roots'], [])

    def test_all_three_principal_packages_remain(self):
        roots = set(self.plan['principal_union_roots'])
        for name in ('rooted_enumeration_package', 'cardinal_structure_package', 'dense_statistics_package'):
            self.assertIn('ReducibleFlow.Statement.'+name, roots)

    def test_unclassified_graph_and_algorithm_claims_remain(self):
        entry = self.plan['entries']['statistics']
        for name in entry['original_roots']:
            if name not in scope.STATISTICS_SUPPORT:
                self.assertIn(name, entry['principal_roots'])
        self.assertIn('ReducibleFlow.Statement.gamma_block_determinant', entry['principal_roots'])
        self.assertIn('ReducibleFlow.Formal.transported_focus_some_iff', entry['principal_roots'])

    def test_computational_data_cannot_be_reclassified(self):
        with self.assertRaises(AssertionError):
            scope.proposition_helper(dict(name='ReducibleFlow.Statement.fake', kind='definition'), {})

    def test_outputs_are_reproducible_and_not_promoted(self):
        for name, value in self.outputs.items():
            self.assertEqual((scope.ROOT/name).read_bytes(), value, name)
        self.assertFalse(self.plan['verification_complete'])
        self.assertFalse(self.plan['registry_entry_complete'])
        self.assertEqual(set(self.plan['entries']), {'rooted', 'structure', 'statistics'})


if __name__ == '__main__':
    unittest.main()
