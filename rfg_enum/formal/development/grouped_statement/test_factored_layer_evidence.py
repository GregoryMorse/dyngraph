"""Reject stale, weakened, or over-promoted factored-layer evidence."""
import copy
import unittest
from unittest.mock import patch
import validate_factored_layer as validator


class FactoredEvidenceTests(unittest.TestCase):
    def reject(self,directory,filename,mutate):
        original = validator.read
        target = directory/filename
        bad = copy.deepcopy(original(target))
        mutate(bad)
        with patch.object(validator,'read',side_effect=lambda path:bad if path==target else original(path)):
            with self.assertRaises(AssertionError):
                validator.validate()

    def test_current_proofs_and_scope(self):
        result = validator.validate()
        self.assertTrue(result['all_eight_layer_clauses_preserved'])
        self.assertTrue(result['all_24_fields_and_36_principal_roots_preserved'])
        self.assertEqual(result['statistics_line_reduction'],87)
        self.assertTrue(result['profiles']['component']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['profiles']['statistics']['within_Challenge_caps'])
        self.assertFalse(result['profiles']['statistics']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['public_generators_or_OEIS_data_changed'])
        self.assertFalse(result['whole_paper_complete'])

    def test_stale_native_proof_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r['checks'][0].update(sha256='0'*64))

    def test_failed_native_batch_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r.update(success=False))

    def test_missing_equivalence_root_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_forbidden_axiom_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',lambda r:r['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_missing_principal_root_rejected(self):
        self.reject(validator.FULL,'STATEMENT_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_failed_comparison_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(success=False))

    def test_altered_checker_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(cli_source_sha256='0'*64))

    def test_computational_hole_rejected(self):
        self.reject(validator.FULL,'DATA_AUDIT.json',lambda r:r.update(no_computational_holes=False))

    def test_false_size_rejected(self):
        self.reject(validator.FULL,'BUILD_REPORT.json',lambda r:r.update(lines=999))

    def test_universe_order_regression_rejected(self):
        self.reject(validator.SMALL,'BUILD_REPORT.json',lambda r:r.update(source_universe_order=['q','u','v','w']))

    def test_failed_diagnostic_cannot_be_promoted(self):
        self.reject(validator.SMALL,'UNIVERSE_COMPARISON_FAILURE.json',lambda r:r.update(success=True))


if __name__ == '__main__':
    unittest.main()
