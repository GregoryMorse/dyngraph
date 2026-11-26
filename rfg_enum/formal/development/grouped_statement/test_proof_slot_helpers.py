"""Source-slicing regressions; native receipts remain a separate gate."""
from pathlib import Path
import json
import re
import unittest

from prune_proof_slot_helpers import spans, SOURCE_HELPERS

ROOT = Path(__file__).resolve().parent


class ProofSlotSourceTests(unittest.TestCase):
    def test_spans_do_not_consume_attributes_or_namespace_boundaries(self):
        text = ('namespace ReducibleFlow.Formal\n'
                'def alpha : Nat := 1\n\n'
                'theorem beta : True := by trivial\n\n'
                'attribute [local instance] beta\n\n'
                'end ReducibleFlow.Formal\n'
                'namespace ReducibleFlow.Statement\n'
                'def alpha : Nat := 2\n\n'
                'end ReducibleFlow.Statement\n')
        result = spans(text)
        self.assertEqual(set(result), {'ReducibleFlow.Formal.alpha', 'ReducibleFlow.Formal.beta',
                                       'ReducibleFlow.Statement.alpha'})
        self.assertNotIn('attribute', result['ReducibleFlow.Formal.beta'][2])
        self.assertNotIn('end ', result['ReducibleFlow.Statement.alpha'][2])

    def test_only_three_source_constructor_roots_are_separated(self):
        self.assertEqual(SOURCE_HELPERS, {'ReducibleFlow.Formal.GraphIso.' + method
                                         for method in ('refl', 'symm', 'trans')})

    def test_twenty_core_clauses_are_unchanged(self):
        key = 'ReducibleFlow.Statement.RecurrenceCoreSpecification'
        original = spans((ROOT / 'explicit_core/CoreElectionChallenge.lean').read_text(encoding='utf-8'))[key][2]
        current = spans((ROOT / 'compact_core/CompactCoreChallenge.lean').read_text(encoding='utf-8'))[key][2]
        normalize = lambda value: re.sub(r'\s+', ' ', re.sub(r'→\s*', '→ ', value)).strip()
        self.assertEqual(normalize(original), normalize(current))
        self.assertEqual(len(re.findall(r'^  \w+ :', current, re.M)), 20)

    def test_exact_registered_ports_are_unchanged(self):
        before = json.loads((ROOT / 'explicit_kernel/comparator.json').read_text())
        after = json.loads((ROOT / 'compact_core/comparator.json').read_text())
        self.assertEqual(before['definition_names'], after['definition_names'])
        self.assertEqual(len(after['definition_names']), 6)
        self.assertEqual(set(after['permitted_axioms']), {'propext', 'Quot.sound', 'Classical.choice'})


if __name__ == '__main__':
    unittest.main()
