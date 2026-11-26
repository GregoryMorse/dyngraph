"""Guard the exact histogram state domain, not an unproved speed/size claim."""
from pathlib import Path
import copy
import json
import re
import unittest
from validate_dense_refined_state import validate

ROOT = Path(__file__).resolve().parent
MODEL = (ROOT/'DenseRefinedStateModels.lean').read_text(encoding='utf-8')
PROOFS = (ROOT/'DenseRefinedStatePackages.lean').read_text(encoding='utf-8')


class DenseRefinedStateShapeTests(unittest.TestCase):
    def test_populations_are_unbounded_naturals(self):
        self.assertIn('olderPhysical : (Nat×Bool) → Nat', MODEL)
        self.assertNotIn('→ Fin', MODEL)

    def test_direct_validity_preserves_the_four_semantic_guards(self):
        block = MODEL.split('structure DenseRefinedValid', 1)[1].split('\nend ', 1)[0]
        self.assertEqual(re.findall(r'(?m)^  (\w+) :', block),
            ['plain', 'returnSupport', 'remainingBound', 'degreeBound'])
        self.assertIn('width-denseRefinedRemaining cones width cache', block)

    def test_public_state_does_not_call_a_native_decoder_or_counter(self):
        for forbidden in ('denseRefinedDecode', 'denseRefinedClasses',
                          'LayerRefinedProductionCacheData', 'layerRefinedProductionClassHistogram',
                          'Nat.card', 'Classical.choose', 'Classical.choice'):
            self.assertNotIn(forbidden, MODEL)

    def test_realization_is_both_directions_and_keeps_native_validity(self):
        block = PROOFS.split('theorem dense_refined_valid_realization', 1)[1]
        block = block.split('\ntheorem ', 1)[0]
        self.assertIn('DenseRefinedValid cones focus width cache ↔', block)
        self.assertIn('LayerRefinedProductionCacheValid cones focus width native', block)
        self.assertIn('denseRefinedEncode native=cache', block)
        self.assertIn('dense_refined_decode_valid', block)
        self.assertIn('dense_refined_encode_valid', block)

    def test_canonicalization_identity_is_unconditional(self):
        block = PROOFS.split('theorem dense_refined_canonical_histogram', 1)[1]
        block = block.split('\nprivate theorem ', 1)[0]
        self.assertNotIn('(bounded', block)
        self.assertNotIn('(valid', block)
        self.assertIn('denseDegreeClip cap', block)

    def test_no_admissions_or_custom_axioms(self):
        for source in (MODEL, PROOFS):
            self.assertIsNone(re.search(r'\b(sorry|admit|axiom|native_decide)\b', source))


class DenseRefinedStateReceiptTests(unittest.TestCase):
    def setUp(self):
        profile = ROOT/'dense_refined_state'
        self.compilation = json.loads((profile/'COMPILATION.json').read_text(encoding='utf-8'))
        self.audit = json.loads((profile/'STATEMENT_DEPENDENCIES.json').read_text(encoding='utf-8'))

    def test_exact_current_evidence_passes_without_promoting_release(self):
        result = validate(self.compilation, self.audit)
        self.assertEqual(result['representation_theorem_roots'], 21)
        for flag in ('registry_entry_complete', 'release_root_migrated',
                     'full_recurrence_transport_proved', 'independent_comparator_nanoda_replay',
                     'whole_subject_size_improvement_measured'):
            self.assertIs(result[flag], False)

    def test_stale_source_is_rejected(self):
        altered = copy.deepcopy(self.compilation)
        altered['checks'][0]['sha256'] = '0'*64
        with self.assertRaises(AssertionError):
            validate(altered, self.audit)

    def test_wrong_resource_cap_is_rejected(self):
        altered = copy.deepcopy(self.compilation)
        altered['limits']['memory.max'] = str(9*1024**3)
        with self.assertRaises(AssertionError):
            validate(altered, self.audit)

    def test_missing_proof_root_is_rejected(self):
        altered = copy.deepcopy(self.audit)
        altered['roots'].pop()
        with self.assertRaises(AssertionError):
            validate(self.compilation, altered)

    def test_extra_axiom_is_rejected(self):
        altered = copy.deepcopy(self.audit)
        altered['root_axioms'][0]['axioms'].append('sorryAx')
        with self.assertRaises(AssertionError):
            validate(self.compilation, altered)

    def test_false_whole_paper_label_is_rejected(self):
        altered = copy.deepcopy(self.audit)
        altered['whole_paper_complete'] = True
        with self.assertRaises(AssertionError):
            validate(self.compilation, altered)


if __name__ == '__main__':
    unittest.main()
