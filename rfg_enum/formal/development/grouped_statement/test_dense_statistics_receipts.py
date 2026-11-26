"""Reject stale, incomplete or falsely promoted full-subject evidence."""
import copy
import unittest
from validate_dense_statistics_compilation import read, validate


class DenseStatisticsReceiptTests(unittest.TestCase):
    def setUp(self):
        self.compilation = read('COMPILATION.json')
        self.build = read('BUILD_REPORT.json')
        self.reports = {name: read(name) for name in ('STATEMENT_DEPENDENCIES.json',
            'LEGACY_EQUIVALENCE_DEPENDENCIES.json', 'HISTOGRAM_EQUIVALENCE_DEPENDENCIES.json')}

    def test_current_complete_source_evidence_passes_but_caps_and_release_do_not(self):
        result = validate(self.compilation, self.reports, self.build)
        self.assertEqual(result['whole_subject_clause_count'], 24)
        self.assertEqual(result['refined_contract_clause_count'], 4)
        self.assertIs(result['full_recurrence_and_arbitrary_continuation_transport_proved'], True)
        for flag in ('final_size_gate_pass', 'registry_entry_complete', 'release_root_migrated',
                     'official_comparator_nanoda_replay', 'actual_independent_data_hole_audit'):
            self.assertIs(result[flag], False)

    def test_failed_batch_cannot_be_relabeled_as_passing_sources(self):
        bad = copy.deepcopy(self.compilation)
        bad['success'] = False
        with self.assertRaises(AssertionError):
            validate(bad, self.reports, self.build)

    def test_stale_new_source_is_rejected(self):
        bad = copy.deepcopy(self.compilation)
        bad['checks'][0]['sha256'] = '0'*64
        with self.assertRaises(AssertionError):
            validate(bad, self.reports, self.build)

    def test_missing_helper_root_is_rejected(self):
        bad = copy.deepcopy(self.reports)
        bad['STATEMENT_DEPENDENCIES.json']['roots'].pop()
        with self.assertRaises(AssertionError):
            validate(self.compilation, bad, self.build)

    def test_extra_axiom_is_rejected(self):
        bad = copy.deepcopy(self.reports)
        bad['HISTOGRAM_EQUIVALENCE_DEPENDENCIES.json']['root_axioms'][0]['axioms'].append('sorryAx')
        with self.assertRaises(AssertionError):
            validate(self.compilation, bad, self.build)

    def test_fake_size_measurement_is_rejected(self):
        bad = copy.deepcopy(self.build)
        bad['lines'] = 1000
        with self.assertRaises(AssertionError):
            validate(self.compilation, self.reports, bad)


if __name__ == '__main__':
    unittest.main()
