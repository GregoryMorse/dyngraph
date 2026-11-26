"""Restore the compatible source universe order without touching any term."""
import ast
import unittest
from build_program_interface_v7 import stock_tree
from build_program_interface_v10 import layer_universe_order,layer_tree
from build_program_interface_v11 import full_universe_order


class LayerUniverseTests(unittest.TestCase):
    def test_native_source_order(self):
        self.assertEqual(layer_universe_order({'q','u','v','w'}),['u','v','w','q'])

    def test_unexpected_universe_rejected(self):
        with self.assertRaises(AssertionError):
            layer_universe_order({'u','v','w','q','z'})

    def test_missing_universe_rejected(self):
        with self.assertRaises(AssertionError):
            layer_universe_order({'u','v','w'})

    def test_only_global_universe_sort_is_changed(self):
        before = ast.dump(stock_tree(),include_attributes=False)
        after = ast.dump(layer_tree(),include_attributes=False)
        self.assertEqual(after,before.replace("id='sorted', ctx=Load()), args=[Name(id='universes'",
            "id='layer_universe_order', ctx=Load()), args=[Name(id='universes'",1))

    def test_full_subject_extra_universe_is_explicit(self):
        self.assertEqual(full_universe_order({'u','v','w','q','z'}),['u','v','w','q','z'])

    def test_unexpected_full_subject_universe_rejected(self):
        with self.assertRaises(AssertionError):
            full_universe_order({'u','v','w','q','z','fresh'})


if __name__ == '__main__':
    unittest.main()
