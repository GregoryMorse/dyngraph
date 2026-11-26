"""Reject stale, weakened or over-promoted scalar-rewrite evidence."""
import copy
import unittest
from unittest.mock import patch
import validate_scalar_degree as validator


class ScalarEvidenceTests(unittest.TestCase):
    def reject(self,directory,filename,mutate):
        original = validator.read
        target = directory/filename
        bad = copy.deepcopy(original(target))
        mutate(bad)
        with patch.object(validator,'read',side_effect=lambda path:bad if path==target else original(path)):
            with self.assertRaises(AssertionError):
                validator.validate()

    def test_current_evidence_and_scope(self):
        result = validator.validate()
        self.assertTrue(result['all_36_principal_roots_preserved'])
        self.assertTrue(result['full_statistics_contract_two_way_equivalence_proved'])
        self.assertEqual(result['statistics_line_reduction'],90)
        self.assertTrue(result['profiles']['component']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['profiles']['statistics']['within_Challenge_caps'])
        self.assertFalse(result['profiles']['statistics']['official_Comparator_Lean_NanoDa_pass'])
        self.assertFalse(result['whole_paper_complete'])
        self.assertFalse(result['promotes_current_registry_layout'])

    def test_stale_proof_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r['checks'][0].update(sha256='0'*64))

    def test_failed_proof_batch_rejected(self):
        self.reject(validator.SMALL,'COMPILATION.json',lambda r:r.update(success=False))

    def test_forbidden_axiom_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',
            lambda r:r['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_missing_equivalence_root_rejected(self):
        self.reject(validator.SMALL,'EQUIVALENCE_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_missing_principal_root_rejected(self):
        self.reject(validator.FULL,'STATEMENT_DEPENDENCIES.json',lambda r:r['roots'].pop())

    def test_failed_comparator_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(success=False))

    def test_unpinned_kernel_rejected(self):
        self.reject(validator.SMALL,'COMPARISON.json',lambda r:r.update(nanoda_sha256='0'*64))

    def test_computational_hole_rejected(self):
        self.reject(validator.FULL,'DATA_AUDIT.json',lambda r:r.update(no_computational_holes=False))

    def test_false_size_rejected(self):
        self.reject(validator.FULL,'BUILD_REPORT.json',lambda r:r.update(lines=999))

    def test_missing_arithmetic_context_rejected(self):
        self.reject(validator.FULL,'BUILD_REPORT.json',lambda r:r['source_arithmetic_contexts'].pop())

    def test_faked_emitter_pass_rejected(self):
        self.reject(validator.SMALL,'BUILD_REPORT.json',
            lambda r:r['proof_port_protocol'].update(independent_comparator_pass=True))


if __name__ == '__main__':
    unittest.main()
