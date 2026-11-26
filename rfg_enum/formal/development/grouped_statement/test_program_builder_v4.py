"""v4 changes no extraction behavior except refusing oversized Lean output."""
import ast
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parent


def parsed(name):
    tree = ast.parse((ROOT/name).read_text(encoding='utf-8'))
    assert isinstance(tree.body[0], ast.Expr)
    assert isinstance(tree.body[0].value, ast.Constant)
    assert isinstance(tree.body[0].value.value, str)
    tree.body.pop(0)
    return tree


def guard_and_body():
    tree = parsed('build_program_interface_v4.py')
    candidates = [node for node in tree.body if isinstance(node, ast.Assert)
        and ast.unparse(node.test) == 'len(claim.splitlines()) <= 10000']
    assert len(candidates) == 1
    guard = candidates[0]
    tree.body.remove(guard)
    return guard, tree


class BuilderGuardTests(unittest.TestCase):
    def test_same_extraction_as_v3(self):
        _, body = guard_and_body()
        self.assertEqual(ast.dump(body), ast.dump(parsed('build_program_interface_v3.py')))

    def execute_guard(self, lines):
        guard, _ = guard_and_body()
        unit = ast.Module(body=[guard], type_ignores=[])
        exec(compile(unit, '<builder-source-size-guard>', 'exec'),
            {'claim': 'one physical line\n'*lines})

    def test_exact_source_limit_is_allowed(self):
        self.execute_guard(10000)

    def test_oversized_source_is_rejected_before_writing(self):
        with self.assertRaises(AssertionError):
            self.execute_guard(10001)


if __name__ == '__main__':
    unittest.main()
