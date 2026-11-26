"""The subject partition must reject omitted, duplicated or reopened rows."""
from pathlib import Path
import copy
import json
import tempfile
import unittest
from check_entry_subject_plan import subject_crosswalk


class SubjectPlanTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(__file__).resolve().parent
        self.formal = self.root.parent.parent
        self.claims = json.loads((self.formal/'PRINCIPAL_CLAIMS.json').read_text(encoding='utf-8'))
        self.proofs = json.loads((self.formal/'proof_map.json').read_text(encoding='utf-8'))
        self.plan = json.loads((self.root/'ENTRY_SUBJECT_PLAN.json').read_text(encoding='utf-8'))

    def check(self, mutate):
        plan, claims, proofs = copy.deepcopy(self.plan), copy.deepcopy(self.claims), copy.deepcopy(self.proofs)
        mutate(plan, claims, proofs)
        with tempfile.TemporaryDirectory(prefix='enum-subject-plan-') as directory:
            formal = Path(directory)
            for name, data in [('PRINCIPAL_CLAIMS.json',claims),('proof_map.json',proofs),('plan.json',plan)]:
                (formal/name).write_text(json.dumps(data), encoding='utf-8')
            return subject_crosswalk(formal, formal/'plan.json')

    def test_genuine_partition(self):
        result = self.check(lambda p,c,f: None)
        self.assertEqual(result['rows_preserved'],74)
        self.assertEqual([len(entry['assigned_rows']) for entry in result['entries']],[13,33,28])
        self.assertFalse(result['all_final_entries_verified'])

    def test_missing_family(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: p['entries'][0]['default_families'].pop())

    def test_duplicate_family(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: p['entries'][1]['default_families'].append('labeled'))

    def test_missing_proof_row(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: f.pop('thm:W'))

    def test_reopened_proof(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: f['thm:W'].update(status='open'))

    def test_unknown_override(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: p['row_overrides'].update({'not-a-row':'rooted_enumeration'}))

    def test_fourth_entry(self):
        with self.assertRaises(AssertionError):
            self.check(lambda p,c,f: p['entries'].append({'id':'fourth','default_families':[]}))


if __name__ == '__main__':
    unittest.main()
