"""Scope and literal-builder guards; not substitutes for Lean verification."""
from pathlib import Path
import ast
import re
import unittest
from build_program_interface_v7 import stock_tree
from build_program_interface_v12 import IMPORT,determinant_tree,determinant_universe_order

ROOT = Path(__file__).resolve().parent


def body(module,structure):
    return (ROOT/(module+'.lean')).read_text(encoding='utf-8').split(
        'structure '+structure+' : Prop where',1)[1].split('\nend ',1)[0]


def roots(module):
    return re.findall(r'ReducibleFlow\.(?:Statement|Formal)\.[\w.]+',
        (ROOT/(module+'.lean')).read_text(encoding='utf-8'))


class StandardGammaInterfaceTests(unittest.TestCase):
    def test_all_three_determinant_clauses_are_identical_after_presentation_change(self):
        before = body('GammaDeterminantModels','GammaDeterminantSpecification')
        after = body('StandardGammaDeterminantModels','StandardGammaDeterminantSpecification')
        # Whitespace around equality is immaterial to this source-scope guard.
        normalize = lambda value:re.sub(r'\s+','',value)
        self.assertEqual(normalize(after),normalize(before.replace(
            'gammaDeterminant (finListing n)','standardGammaDeterminant')))
        self.assertEqual(re.findall(r'^  (\w+) :',after,re.M),['trees','nonnegative','forbidden'])

    def test_all_24_statistics_fields_retained(self):
        before = body('FactoredStatisticsModels','FactoredStatisticsSpecification')
        after = body('StandardStatisticsModels','StandardStatisticsSpecification')
        self.assertEqual(after,before.replace('determinant : GammaDeterminantSpecification',
            'determinant : StandardGammaDeterminantSpecification'))
        self.assertEqual(len(re.findall(r'^  \w+ :',after,re.M)),24)

    def test_exactly_two_equivalent_principal_names_change(self):
        before = roots('InspectFactoredStatistics')
        after = roots('InspectStandardStatistics')
        self.assertEqual(len(after),36)
        self.assertEqual(after,[name.replace('.factored_statistics_package','.standard_statistics_package')
            .replace('.gamma_block_determinant','.standard_gamma_block_determinant') for name in before])

    def test_no_emitter_body_or_target_change(self):
        tree = determinant_tree()
        added = [node for node in tree.body if isinstance(node,ast.Assign)
            and IMPORT in ast.dump(node)]
        self.assertEqual(len(added),1)
        tree.body.remove(added[0])
        before = ast.dump(stock_tree(),include_attributes=False)
        after = ast.dump(tree,include_attributes=False)
        self.assertEqual(after,before.replace("id='sorted', ctx=Load()), args=[Name(id='universes'",
            "id='determinant_universe_order', ctx=Load()), args=[Name(id='universes'",1))

    def test_known_native_universe_orders_and_unknown_full_scope(self):
        self.assertEqual(determinant_universe_order({'v','u'}),['u','v'])
        self.assertEqual(determinant_universe_order({'u','v','w','q','z'}),['u','v','w','q','z'])
        with self.assertRaises(AssertionError):
            determinant_universe_order({'u','v','w','q','z','new'})


if __name__=='__main__':
    unittest.main()
