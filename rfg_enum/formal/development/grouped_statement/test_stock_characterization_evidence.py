"""Source-bound proof, exact-comparison and honest-layout regression guards."""
import copy
import unittest
from unittest.mock import patch
import validate_stock_characterization as validator


class CharacterizationEvidenceTests(unittest.TestCase):
    def reject(self, directory, filename, mutate):
        original = validator.read
        target = directory/filename
        bad = copy.deepcopy(original(target))
        mutate(bad)
        with patch.object(validator,'read',side_effect=lambda path: bad if path == target else original(path)):
            with self.assertRaises(AssertionError):
                validator.validate()

    def test_current_proof_and_scope(self):
        result = validator.validate()
        self.assertTrue(result['complete_nine_operand_unique_solution_at_every_cutoff_proved'])
        self.assertTrue(result['all_cutoff_producer_characterization_proved'])
        self.assertTrue(result['profiles']['cycle']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['profiles']['structure']['within_Challenge_caps'])
        self.assertFalse(result['promotes_current_registry_layout'])
        self.assertFalse(result['additional_registry_entry_proposed'])
        self.assertFalse(result['whole_paper_complete'])
        self.assertEqual(result['computational_definition_holes'],0)

    def test_stale_proof_source_rejected(self):
        self.reject(validator.EVIDENCE,'CHARACTERIZATION_COMPILATION.json',
            lambda report:report['checks'][0].update(sha256='0'*64))

    def test_failed_native_job_rejected(self):
        self.reject(validator.EVIDENCE,'TREE_COMPILATION.json',lambda report:report.update(success=False))

    def test_missing_characterization_audit_root_rejected(self):
        self.reject(validator.EVIDENCE,'SUPPORT_DEPENDENCIES.json',lambda report:report['roots'].pop())

    def test_forbidden_axiom_rejected(self):
        self.reject(validator.EVIDENCE,'SUPPORT_DEPENDENCIES.json',
            lambda report:report['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_failed_exact_comparison_rejected(self):
        self.reject(validator.CYCLE,'COMPARISON.json',lambda report:report.update(success=False))

    def test_computational_hole_rejected(self):
        self.reject(validator.STRUCTURE,'DATA_AUDIT.json',lambda report:report.update(no_computational_holes=False))

    def test_failed_diagnostic_cannot_be_relabeled_success(self):
        self.reject(validator.EVIDENCE,'SIGMA_CERTIFICATE_COMPARISON_FAILURE.json',lambda report:report.update(success=True))


if __name__ == '__main__':
    unittest.main()
