"""Negative controls for source-bound registry-scope evidence."""
import copy
import unittest
from unittest.mock import patch
from validate_registry_scope import EVIDENCE, MODULES, ROOT, read, source_checks, rooted_independent


class ScopeEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.receipt = read(EVIDENCE/'COMPILATION.json')
        self.paths = {name: ROOT/(name+'.lean') for name in MODULES}

    def test_current_full_source_receipt(self):
        source_checks(self.receipt, MODULES, self.paths)

    def test_failed_batch_cannot_be_promoted(self):
        bad = copy.deepcopy(self.receipt)
        bad['success'] = False
        with self.assertRaises(AssertionError):
            source_checks(bad, MODULES, self.paths)

    def test_source_mismatch_is_rejected(self):
        bad = copy.deepcopy(self.receipt)
        bad['checks'][0]['sha256'] = '0'*64
        with self.assertRaises(AssertionError):
            source_checks(bad, MODULES, self.paths)

    def test_unbounded_memory_is_rejected(self):
        bad = copy.deepcopy(self.receipt)
        bad['limits']['memory.max'] = 'max'
        with self.assertRaises((AssertionError, ValueError)):
            source_checks(bad, MODULES, self.paths)

    def test_swap_is_rejected(self):
        bad = copy.deepcopy(self.receipt)
        bad['limits']['memory.swap.max'] = '1024'
        with self.assertRaises(AssertionError):
            source_checks(bad, MODULES, self.paths)

    def test_passing_prefix_is_explicit_not_whole_job_success(self):
        receipt = read(EVIDENCE/'STRUCTURE_PASS_STATISTICS_FAIL_DIAGNOSTIC.json')
        modules = ['RegistryStructureChallenge', 'InspectRegistryStructureData']
        paths = {'RegistryStructureChallenge': ROOT/'registry_structure/RegistryStructureChallenge.lean',
            'InspectRegistryStructureData': ROOT/'InspectRegistryStructureData.lean'}
        source_checks(receipt, modules, paths, passed_prefix_only=True)
        self.assertFalse(receipt['success'])
        with self.assertRaises(AssertionError):
            source_checks(receipt, modules, paths)

    def reject_rooted(self, mutate):
        comparison = read(ROOT/'registry_rooted/COMPARISON.json')
        mutate(comparison)
        def selected(path):
            return comparison if path.name == 'COMPARISON.json' else read(path)
        with patch('validate_registry_scope.read', side_effect=selected):
            with self.assertRaises(AssertionError):
                rooted_independent()

    def test_current_rooted_official_evidence(self):
        self.assertTrue(rooted_independent()['official_comparator_Lean_NanoDa_pass'])

    def test_wrong_comparator_pin_is_rejected(self):
        self.reject_rooted(lambda report: report.update(cli_source_sha256='0'*64))

    def test_wrong_kernel_pin_is_rejected(self):
        self.reject_rooted(lambda report: report.update(nanoda_sha256='0'*64))

    def test_missing_official_command_is_rejected(self):
        self.reject_rooted(lambda report: report['commands'].pop())

    def test_failed_official_run_is_rejected(self):
        self.reject_rooted(lambda report: report.update(success=False))

    def test_source_mismatch_in_official_evidence_is_rejected(self):
        self.reject_rooted(lambda report: report['sources'].update({'RegistryRootedChallenge.lean': '0'*64}))


if __name__ == '__main__':
    unittest.main()
