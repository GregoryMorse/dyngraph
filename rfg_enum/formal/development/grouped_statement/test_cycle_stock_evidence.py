"""Scope/evidence guards for the full finite-stock representation pilot."""
import copy
import unittest
from unittest.mock import patch
import validate_cycle_stock_experiment as validator


class StockEvidenceTests(unittest.TestCase):
    def test_current_complete_experiment(self):
        result = validator.validate()
        self.assertTrue(result['complete_structural_contract_equivalence_pass'])
        self.assertTrue(result['concrete_degree_window_and_x_contraction_proved'])
        self.assertEqual(result['structural_line_increase'],83)
        self.assertFalse(result['promotes_current_registry_layout'])
        self.assertFalse(result['concrete_bounded_cycle_fixed_point_uniqueness_proved'])
        self.assertFalse(result['characterized_data_holes_introduced'])
        self.assertFalse(result['whole_paper_complete'])
        self.assertTrue(all(not p['official_Comparator_Lean_NanoDa_pass'] for p in result['profiles'].values()))

    def reject(self, directory, filename, mutate):
        original = validator.read
        target = directory/filename
        bad = copy.deepcopy(original(target))
        mutate(bad)
        def selected(path):
            return bad if path == target else original(path)
        with patch.object(validator,'read',side_effect=selected):
            with self.assertRaises(AssertionError):
                validator.validate()

    def test_wrong_current_source_hash_is_rejected(self):
        self.reject(validator.CYCLE,'COMPILATION.json',lambda report: report['checks'][0].update(sha256='0'*64))

    def test_missing_equivalence_root_is_rejected(self):
        self.reject(validator.CYCLE,'EQUIVALENCE_DEPENDENCIES.json',lambda report: report['roots'].pop())

    def test_prohibited_axiom_is_rejected(self):
        self.reject(validator.CYCLE,'EQUIVALENCE_DEPENDENCIES.json',
            lambda report: report['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_computational_hole_is_rejected(self):
        self.reject(validator.STRUCTURE,'INDEPENDENT_DATA_AUDIT.json',
            lambda report: report.update(no_computational_holes=False))

    def test_failed_filtration_job_cannot_be_promoted(self):
        self.reject(validator.CYCLE,'FILTRATION_COMPILATION.json',lambda report: report.update(success=False))


if __name__ == '__main__':
    unittest.main()
