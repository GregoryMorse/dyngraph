"""Keep the histogram rewrite full-scope, literal and representation-exact."""
from pathlib import Path
import json
import re
import unittest
from build_dense_statistics_audit import expected

ROOT = Path(__file__).resolve().parent


def source(name):
    return (ROOT/name).read_text(encoding='utf-8')


def structure(name, declaration):
    rest = source(name).split('structure '+declaration, 1)[1]
    return rest.split('\nend ', 1)[0].strip()


def roots(name, index=0):
    block = source(name).split('#audit_statement [')[index+1].split('] to ', 1)[0]
    return re.findall(r'ReducibleFlow\.(?:Formal|Statement)\.[\w.]+', block)


class DenseStatisticsShapeTests(unittest.TestCase):
    def test_all_twenty_four_clauses_are_identical_except_proved_replacement(self):
        old = structure('QuotientStatisticsModels.lean', 'QuotientStatisticsSpecification')
        new = structure('DenseStatisticsModels.lean', 'DenseStatisticsSpecification')
        self.assertEqual(len(re.findall(r'(?m)^  \w+ :', old)), 24)
        self.assertEqual(new, old.replace('PopulationSharedRefinedSpecification.{u}',
            'DenseHistogramSpecification.{u}'))

    def test_full_refined_contract_and_guards_remain(self):
        body = structure('DenseHistogramSpecificationModels.lean', 'DenseHistogramSpecification')
        self.assertEqual(re.findall(r'(?m)^  (\w+) :', body), ['recurrence', 'fuel', 'smaller', 'root'])
        self.assertEqual(body.count('DenseRefinedValid cones focus width cache'), 3)
        self.assertIn('childValid : DenseRefinedValid cones focus width child', body)
        self.assertIn('denseRefinedRemaining cones width cache≤fuel', body)
        self.assertIn('layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight', body)

    def test_all_old_main_and_support_roots_are_retained_in_order(self):
        old = roots('InspectQuotientStatistics.lean')
        old = [name.replace('quotient_statistics_package', 'dense_statistics_package') for name in old]
        self.assertEqual(roots('InspectDenseStatistics.lean'), old)
        self.assertEqual(roots('InspectDenseStatisticsLegacy.lean'), roots('InspectQuotientStatistics.lean', 1))

    def test_inspector_generation_reproduces_exactly(self):
        outputs = expected()
        for name, value in outputs.items():
            self.assertEqual((ROOT/name).read_bytes(), value)
        self.assertEqual(json.loads(outputs['DENSE_STATISTICS_AUDIT_INPUTS.json'])['omitted_main_or_support_roots'], [])

    def test_closed_program_has_no_native_decoder_or_count_oracle(self):
        text = source('DenseHistogramRecurrenceModels.lean')
        for forbidden in ('denseRefinedDecode', 'denseBudgetDecode', 'denseNativeLift',
                          'LayerRefinedProductionCacheData', 'Nat.card', 'Classical.choose', 'Classical.choice'):
            self.assertNotIn(forbidden, text)
        self.assertIn('Nat.rec (fun cache key histogram => denseTerminalValue', text)
        self.assertIn('denseRefinedStep cones focus width cache prior key histogram', text)

    def test_terminal_does_not_clip_degree_or_turn_return_into_physical_population(self):
        text = source('DenseHistogramTerminalModels.lean')
        self.assertNotIn('denseDegreeClip', text)
        self.assertIn('denseTerminalEscapeMass width cache.previousPhysical cache.olderPhysical', text)
        self.assertIn('output.fst tag+denseReturnBin cache.returnStatus tag', text)
        self.assertIn('status=1 ∨ status=2', text)

    def test_converse_transports_arbitrary_native_callbacks(self):
        text = source('DenseHistogramSpecificationPackages.lean')
        self.assertIn('←dense_refined_step_native_lift', text)
        self.assertIn('dense_budget_decode_valid cones focus width child childValid', text)
        self.assertIn('apply h.smaller', text)
        self.assertIn('dense_histogram_specification_iff.mpr population_shared_refined_package', text)

    def test_new_sources_respect_source_guard_and_have_no_admissions(self):
        modules = ['PopulationKernelLaws', 'DenseStatisticsModels', 'DenseStatisticsPackages',
            'DenseStatisticsSolutionRoot', 'InspectDenseStatistics', 'InspectDenseStatisticsLegacy',
            'InspectDenseHistogramEquivalence']
        modules += [path.stem for path in ROOT.glob('DenseHistogram*.lean')]
        for name in modules:
            text = source(name+'.lean')
            self.assertTrue(text.startswith('module\n'), name)
            self.assertLessEqual(len(text.splitlines()), 10000, name)
            self.assertIsNone(re.search(r'\b(sorry|admit|native_decide)\b', text), name)


if __name__ == '__main__':
    unittest.main()
