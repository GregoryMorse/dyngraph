"""Reject stale, weakened or over-promoted standard-determinant evidence."""
import copy
import unittest
from unittest.mock import patch
import validate_standard_gamma as validator


class StandardGammaEvidenceTests(unittest.TestCase):
    def reject(self,directory,filename,mutate):
        original = validator.read
        target = directory/filename
        bad = copy.deepcopy(original(target))
        mutate(bad)
        with patch.object(validator,'read',side_effect=lambda path:bad if path==target else original(path)):
            with self.assertRaises(AssertionError):
                validator.validate()

    def test_current_evidence_and_exact_scope(self):
        result = validator.validate()
        self.assertTrue(result['all_matrix_determinant_identity_proved'])
        self.assertTrue(result['all_24_fields_and_36_principal_claims_preserved'])
        self.assertEqual(result['principal_name_changes'],2)
        self.assertEqual(result['statistics_line_reduction'],8)
        self.assertTrue(result['profiles']['component']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['profiles']['statistics']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['profiles']['statistics']['within_Challenge_caps'])
        self.assertFalse(result['whole_paper_complete'])

    def test_stale_native_source_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r['checks'][0].update(sha256='0'*64))

    def test_failed_native_batch_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r.update(success=False))

    def test_original_failure_cannot_be_promoted(self):
        self.reject(validator.SMALL,'INITIAL_COMPILATION_FAILURE.json',lambda r:r.update(success=True))

    def test_missing_equivalence_root_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_forbidden_axiom_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',lambda r:r['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_missing_principal_claim_rejected(self):
        self.reject(validator.FULL,'STATEMENT_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_altered_official_checker_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(cli_source_sha256='0'*64))

    def test_failed_comparison_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(success=False))

    def test_computational_hole_rejected(self):
        self.reject(validator.FULL,'DATA_AUDIT.json',lambda r:r.update(no_computational_holes=False))

    def test_false_size_rejected(self):
        self.reject(validator.FULL,'BUILD_REPORT.json',lambda r:r.update(lines=999))

    def test_failed_dependency_build_rejected(self):
        self.reject(validator.SMALL,'DEPENDENCY_BUILD.json',lambda r:r.update(success=False))

    def test_altered_dependency_driver_rejected(self):
        self.reject(validator.SMALL,'DEPENDENCY_BUILD.json',lambda r:r.update(driver_sha256='0'*64))


if __name__=='__main__':
    unittest.main()
