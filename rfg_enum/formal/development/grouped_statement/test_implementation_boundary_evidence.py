"""In-memory negative controls; never alter evidence or source files."""
import copy
import unittest
from unittest.mock import patch
import validate_implementation_boundary as validation
import validate_standard_gamma as profiles
from validate_cycle_stock_experiment import audit, read
from validate_registry_scope import source_checks


class BoundaryEvidenceTests(unittest.TestCase):
    def native(self, change):
        receipt = copy.deepcopy(read(validation.EVIDENCE/'COMPILATION.json'))
        change(receipt)
        with self.assertRaises(AssertionError):
            source_checks(receipt, validation.MODULES,
                {name: validation.ROOT/(name+'.lean') for name in validation.MODULES})

    def test_stale_proof_hash_rejected(self):
        self.native(lambda report: report['checks'][2].update(sha256='0'*64))

    def test_wrong_toolchain_rejected(self):
        self.native(lambda report: report.update(toolchain='Lean (version 4.34.0)'))

    def test_over_memory_limit_rejected(self):
        self.native(lambda report: report['limits'].update({'memory.max': str(9*1024**3)}))

    def test_swap_rejected(self):
        self.native(lambda report: report['limits'].update({'memory.swap.max': '1'}))

    def test_nonterminal_success_claim_rejected(self):
        self.native(lambda report: report['checks'][2].update(exit_code=1))

    def support(self, change):
        report = copy.deepcopy(read(validation.EVIDENCE/'SUPPORT_DEPENDENCIES.json'))
        change(report)
        with self.assertRaises(AssertionError):
            audit(report, validation.roots('InspectImplementationBoundarySupport'))

    def test_missing_support_root_rejected(self):
        self.support(lambda report: report['roots'].pop())

    def test_forbidden_axiom_rejected(self):
        self.support(lambda report: report['root_axioms'][0]['axioms'].append('sorryAx'))

    def profile(self, filename, change):
        original = profiles.read
        def substituted(path):
            result = original(path)
            if path == validation.FULL/filename:
                result = copy.deepcopy(result)
                change(result)
            return result
        with patch.object(profiles,'read',side_effect=substituted), self.assertRaises(AssertionError):
            profiles.profile(validation.FULL,'MathematicalStatistics')

    def test_computational_hole_rejected(self):
        self.profile('DATA_AUDIT.json', lambda report: report.update(no_computational_holes=False))

    def test_falsified_size_rejected(self):
        self.profile('BUILD_REPORT.json', lambda report: report.update(lines=999))

    def test_nonempty_definition_oracle_list_rejected(self):
        self.profile('comparator.json', lambda report: report['definition_names'].append('countOracle'))


if __name__ == '__main__':
    unittest.main()
