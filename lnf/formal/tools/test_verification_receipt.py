"""Prevent stale or partial receipts from becoming generated completion claims."""
import copy
import unittest
from verification_receipt import PIN, receipt_errors


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        self.expected = {'toolchain': PIN, 'source_sha256': {'a.lean': 'a'},
                         'claims_sha256': 'b', 'papers_sha256': {'paper.tex': 'c'},
                         'ledger_tools_sha256': {'check.py': 'd'},
                         'paper_fully_verified': {'red': True, 'irred': True},
                         'counts': {'red': {'verified': 1}}, 'roots': ['proved']}
        self.report = {k: copy.deepcopy(v) for k, v in self.expected.items() if k != 'roots'}
        self.report.update(audited_roots={'proved': ['propext']}, checked_at_utc='2026-11-14T00:00:00Z')

    def test_matching_receipt(self):
        self.assertEqual(receipt_errors(self.report, self.expected), [])

    def test_stale_bound_fields(self):
        for field in ('source_sha256', 'claims_sha256', 'papers_sha256', 'ledger_tools_sha256', 'counts'):
            with self.subTest(field=field):
                bad = copy.deepcopy(self.report)
                bad[field] = None
                self.assertTrue(receipt_errors(bad, self.expected))

    def test_removed_or_extra_selector(self):
        for roots in ({}, {'proved': [], 'extra': []}):
            bad = dict(self.report, audited_roots=roots)
            self.assertTrue(receipt_errors(bad, self.expected))

    def test_unpermitted_axiom(self):
        bad = dict(self.report, audited_roots={'proved': ['sorryAx']})
        self.assertTrue(receipt_errors(bad, self.expected))

    def test_incomplete_paper(self):
        bad = dict(self.report, paper_fully_verified={'red': True, 'irred': False})
        self.assertTrue(receipt_errors(bad, self.expected))

    def test_wrong_toolchain(self):
        bad = dict(self.report, toolchain='leanprover/lean4:v4.34.0')
        self.assertTrue(receipt_errors(bad, self.expected))

    def test_missing_timestamp(self):
        bad = dict(self.report)
        del bad['checked_at_utc']
        self.assertTrue(receipt_errors(bad, self.expected))


if __name__ == '__main__':
    unittest.main()
