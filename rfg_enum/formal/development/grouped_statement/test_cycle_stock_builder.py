"""The finite-stock emitter may add one canonical import, not relax a gate."""
import ast
from pathlib import Path
import unittest
from build_program_interface_v5 import hooked_tree
from build_program_interface_v7 import stock_tree


class StockBuilderTests(unittest.TestCase):
    def test_only_one_canonical_import_hook_is_added(self):
        before, after = hooked_tree(), stock_tree()
        hooks = [node for node in after.body if isinstance(node, ast.Assign)
            and any(isinstance(target, ast.Subscript) and isinstance(target.value, ast.Name)
                and target.value.id == 'chunks' for target in node.targets)]
        self.assertEqual(len(hooks), 1)
        source = ast.unparse(hooks[0])
        self.assertIn('Mathlib.Data.Finsupp.Basic', source)
        after.body.remove(hooks[0])
        self.assertEqual(ast.dump(before), ast.dump(after))

    def test_principal_producer_is_closed_and_complete(self):
        root = Path(__file__).resolve().parent
        source = (root/'CycleStockModels.lean').read_text(encoding='utf-8')
        self.assertIn('def stockOperands (bound : Nat) : CycleStockOperands', source)
        self.assertNotIn('sorry', source)
        fields = source.split('structure CycleStockOperands where', 1)[1].split('def stockTreeStep', 1)[0]
        self.assertEqual(sum(' : CycleStock' in line for line in fields.splitlines()), 9)
        contract = (root/'CycleStockSpecificationModels.lean').read_text(encoding='utf-8')
        self.assertIn('CardinalInventoryLaw', contract)
        self.assertIn('if numericCycleProfileWeight profile≤bound', contract)
        self.assertNotIn('sorry', contract)


if __name__ == '__main__':
    unittest.main()
