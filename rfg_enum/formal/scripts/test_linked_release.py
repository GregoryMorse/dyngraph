"""Positive and tampering controls for the approved linked-release crosswalk."""
import json
import unittest

from prepare_linked_release import ROOT, read, sha
from validate_linked_release import validate


class LinkedReleaseTests(unittest.TestCase):
    def setUp(self):
        self.coverage = read(ROOT/'INTERFACE_COVERAGE.json')
        self.release = read(ROOT/'palomar/LINKED_RELEASE.json')

    def test_current_release(self):
        result = validate(self.coverage, self.release)
        self.assertEqual(result['original_obligations'], 74)
        self.assertEqual(result['principal_rows'] + result['author_approved_supporting_rows'], 74)
        self.assertFalse(result['public_CI_pass'])

    def test_missing_original_row(self):
        self.coverage['rows'].pop()
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)

    def test_unapproved_scope_change(self):
        row = next(row for row in self.coverage['rows'] if row['role'] == 'principal')
        row['role'] = 'verified_support'
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)

    def test_changed_original_proof_roots(self):
        self.coverage['rows'][0]['preserved_proof_roots'] = ['dummy']
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)

    def test_missing_flat_strong(self):
        row = next(row for row in self.coverage['rows'] if row['id'] == 'prop:fsclosed')
        row['compared_declarations'] = []
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)

    def test_changed_source_hash(self):
        first = next(iter(self.release['source_closure']))
        self.release['source_closure'][first]['sha256'] = '0'*64
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)

    def test_changed_profile(self):
        self.release['entries']['structure']['specified_values'] = 9
        with self.assertRaises(AssertionError):
            validate(self.coverage, self.release)


if __name__ == '__main__':
    outcome = unittest.TextTestRunner(verbosity=1).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(LinkedReleaseTests))
    result = dict(success=outcome.wasSuccessful(), tests_run=outcome.testsRun,
        failures=len(outcome.failures), errors=len(outcome.errors),
        sources={name: sha(ROOT/'scripts'/name) for name in
                 ('prepare_linked_release.py', 'validate_linked_release.py', 'test_linked_release.py')},
        inputs={name: sha(ROOT/name) for name in ('INTERFACE_COVERAGE.json', 'palomar/LINKED_RELEASE.json')},
        scope='Source/layout/coverage bookkeeping controls, not an additional kernel proof or public CI pass.')
    (ROOT/'palomar/LINKED_RELEASE_TESTS.json').write_bytes((json.dumps(result, indent=2)+'\n').encode())
    raise SystemExit(0 if outcome.wasSuccessful() else 1)
