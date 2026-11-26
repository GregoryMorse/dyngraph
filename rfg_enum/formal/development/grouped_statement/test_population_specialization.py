"""The new arithmetic view must preserve all clauses and original bytes."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent
PLAN = json.loads((ROOT/'POPULATION_SPECIALIZATION.json').read_text(encoding='utf-8'))


class PopulationSpecializationTests(unittest.TestCase):
    def test_original_sources_unchanged(self):
        for name, digest in PLAN['unchanged_source_files'].items():
            self.assertEqual(hashlib.sha256((ROOT/name).read_bytes()).hexdigest(), digest, name)

    def test_generated_sources_match_receipt(self):
        for name, digest in PLAN['generated_sources'].items():
            data = (ROOT/name).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), digest, name)
            self.assertLessEqual(len(data.splitlines()), 10000, name)
            self.assertTrue(data.startswith(b'module\n'), name)

    def test_full_contract_field_sets_retained(self):
        pairs = [
            ('TowerRecursiveModels', 'PopulationRecursiveModels', 9),
            ('TowerPlainModels', 'PopulationPlainModels', 4),
            ('SharedRefinedModels', 'PopulationRefinedModels', 4),
            ('ClosedTowerModels', 'PopulationClosedTowerModels', 6),
            ('NormalizedStatisticsModels', 'PopulationStatisticsModels', 24),
        ]
        for old, new, count in pairs:
            before = re.findall(r'(?m)^  (\w+) :(?!=)', (ROOT/(old+'.lean')).read_text(encoding='utf-8'))
            after = re.findall(r'(?m)^  (\w+) :(?!=)', (ROOT/(new+'.lean')).read_text(encoding='utf-8'))
            self.assertEqual(len(before), count, old)
            self.assertEqual(after, before, new)

    def test_reproducible_without_writes(self):
        result = subprocess.run([sys.executable, str(ROOT/'build_population_specialization.py'), '--check'],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout+result.stderr)


if __name__ == '__main__':
    unittest.main()
