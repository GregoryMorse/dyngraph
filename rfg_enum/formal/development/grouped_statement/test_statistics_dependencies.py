"""Dependency diagnostics must not double-count shared code or imply proof."""
import unittest
import measure_statistics_dependencies as census


class StatisticsDependencyTests(unittest.TestCase):
    def test_closure_handles_cycles_and_ignores_external_library_nodes(self):
        rows = {'ReducibleFlow.A':{'dependencies':['ReducibleFlow.B','Mathlib.X']},
            'ReducibleFlow.B':{'dependencies':['ReducibleFlow.A']}}
        self.assertEqual(census.closure(['ReducibleFlow.A'],rows),set(rows))

    def test_missing_project_dependency_is_not_silently_omitted(self):
        with self.assertRaises(AssertionError):
            census.closure(['ReducibleFlow.Absent'],{})

    def test_shared_dependency_is_not_a_unique_saving(self):
        rows = census.footprint_rows({'first':{'a','shared'},'second':{'b','shared'}},
            {'a':2,'b':3,'shared':10})
        self.assertEqual(rows[0]['literal_span_lines'],12)
        self.assertEqual(rows[1]['literal_span_lines'],13)
        self.assertEqual(rows[0]['unique_literal_span_lines'],2)
        self.assertEqual(rows[1]['unique_literal_span_lines'],3)

    def test_current_complete_scope_and_nonverification_flags(self):
        result = census.measure(census.ROOT/'standard_statistics')
        self.assertEqual(result['principal_fields'],24)
        self.assertEqual(result['additional_principal_roots'],35)
        self.assertEqual(len(result['groups']),25)
        self.assertEqual([field for fields in result['cluster_fields'].values() for field in fields],list(census.GROUPS))
        self.assertEqual(len(result['clusters']),3)
        self.assertEqual(result['physical_lines'],5228)
        self.assertLessEqual(result['union_literal_span_lines']+result['unassigned_literal_span_lines'],5228)
        self.assertFalse(result['statement_or_target_modified'])
        self.assertFalse(result['regenerated_Challenge_size'])
        self.assertFalse(result['principal_scope_reclassified'])
        self.assertFalse(result['verification_result'])


if __name__=='__main__':
    unittest.main()
