"""Typed proof-position ports and audited lexical dependency closure."""
import copy
import unittest
from registry_proof_port_repairs import cycle_bound_hole, listing_proof_holes
from prepare_registry_port_report import augment


class RegistryProofPortTests(unittest.TestCase):
    def test_listing_elements_are_copied_verbatim(self):
        prefix = 'def sigmaListing : FiniteListing V where\n  elements := f (g [a,b])\n'
        result, digest = listing_proof_holes(prefix+'  nodup := oldProof\n  complete := oldComplete\n', lambda text: text)
        self.assertEqual(result, prefix+'  nodup := by sorry\n  complete := by sorry\n')
        self.assertEqual(len(digest), 64)

    def test_computational_third_field_cannot_be_erased(self):
        with self.assertRaises(AssertionError):
            listing_proof_holes('def bad : FiniteListing V where\n  elements := xs\n  nodup := p\n  count := 42\n', lambda text: text)

    def test_untyped_listing_is_rejected(self):
        with self.assertRaises(AssertionError):
            listing_proof_holes('def bad : Payload where\n  elements := xs\n  nodup := p\n  complete := q\n', lambda text: text)

    def test_nested_fin_value_is_unchanged(self):
        original = 'def cycleSuccessor (p) (v) : CycleVertices p :=\n  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩\n'
        result, digest = cycle_bound_hole(original)
        self.assertEqual(result, original.replace('Nat.mod_lt _ (cycle_vertex_positive p v)', 'by sorry'))
        self.assertEqual(len(digest), 64)
        with self.assertRaises(AssertionError):
            cycle_bound_hole(original.replace('(v.2.val+1)', '(v.2.val+2)'))

    @staticmethod
    def report(roots, rows):
        return dict(permitted_axioms_only=True, roots=roots,
            root_axioms=[dict(name=name, axioms=[]) for name in roots], declarations=rows)

    def test_derived_report_preserves_raw_roots_and_rows(self):
        prefix = 'ReducibleFlow.Statement.'
        rows = [dict(name=prefix+'gammaPartitionCensus', source_module='Module', kind='definition', dependencies=[]),
            dict(name=prefix+'finitePartitionBlock', source_module='Module', kind='other', dependencies=[])]
        extra = dict(name=prefix+'gamma_choice_finite', source_module='Module', kind='other', dependencies=[])
        main = self.report([prefix+'principal'], rows)
        saved = copy.deepcopy(main)
        support = self.report([extra['name']], rows+[extra])
        result = augment(main, support)
        self.assertEqual(main, saved)
        self.assertEqual(result['roots'], main['roots'])
        self.assertEqual(result['declarations'][:len(rows)], rows)
        self.assertEqual(result['port_derivation']['added_source_dependencies'], [extra['name']])
        self.assertFalse(result['port_derivation']['raw_Lean_report'])

    def test_unaudited_prerequisite_is_rejected(self):
        row = dict(name='ReducibleFlow.Statement.gammaPartitionCensus', source_module='Module', kind='definition', dependencies=[])
        with self.assertRaises(AssertionError):
            augment(self.report([], [row]), self.report([], []))

    def test_prohibited_support_axiom_is_rejected(self):
        support = self.report(['helper'], [])
        support['root_axioms'][0]['axioms'] = ['sorryAx']
        with self.assertRaises(AssertionError):
            augment(self.report([], []), support)


if __name__ == '__main__':
    unittest.main()
