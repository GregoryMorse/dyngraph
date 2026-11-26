"""Adversarial in-memory receipt checks for the rejected word candidate."""
import copy
import unittest
from unittest.mock import patch
import validate_word_principal as check


class WordEvidenceTests(unittest.TestCase):
    def rejected(self,path,change):
        original=check.read
        def altered(target):
            report=original(target)
            if target==path:
                report=copy.deepcopy(report)
                change(report)
            return report
        with patch.object(check,'read',side_effect=altered),self.assertRaises(AssertionError):
            check.validate()

    def test_stale_foundation_source_hash(self):
        self.rejected(check.DIRECTORY/'FOUNDATION_COMPILATION.json',
            lambda report: report['checks'][2].update(sha256='0'*64))

    def test_unlimited_memory_receipt(self):
        self.rejected(check.DIRECTORY/'COMPILATION.json',
            lambda report: report['limits'].update({'memory.max': str(9*1024**3)}))

    def test_missing_principal_position(self):
        self.rejected(check.DIRECTORY/'STATEMENT_DEPENDENCIES.json',lambda report: report['roots'].pop())

    def test_forbidden_support_axiom(self):
        self.rejected(check.DIRECTORY/'SUPPORT_DEPENDENCIES.json',
            lambda report: report['root_axioms'][0]['axioms'].append('sorryAx'))

    def test_falsified_cap_fit(self):
        self.rejected(check.DIRECTORY/'BUILD_REPORT.json',lambda report: report.update(lines=999))

    def test_unconditional_invalid_input_agreement(self):
        self.rejected(check.ROOT/'WORD_STATISTICS_REWRITE.json',
            lambda report: report.update(invalid_input_algorithm_agreement_claimed=True))


if __name__=='__main__':
    unittest.main()
