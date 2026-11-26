"""Proof-only ports must not erase computed fields, targets or size guards."""
import ast
from pathlib import Path
import unittest
from build_program_interface_v5 import hooked_tree
from proof_port_repairs import apply_repairs, final_constructor_proof_hole, setoid_proof_hole

ROOT = Path(__file__).resolve().parent


class ProofPortRepairTests(unittest.TestCase):
    def test_v4_pipeline_is_unchanged_except_one_audited_hook(self):
        tree = hooked_tree()
        hooks = [node for node in tree.body if isinstance(node, ast.Assign)
            and any(isinstance(target, ast.Name) and target.id == 'proof_port_repair_log' for target in node.targets)]
        self.assertEqual(len(hooks), 1)
        tree.body.remove(hooks[0])
        self.assertEqual(ast.dump(tree), ast.dump(ast.parse((ROOT/'build_program_interface_v4.py').read_text(encoding='utf-8'))))

    def test_setoid_relation_and_signature_are_copied_verbatim(self):
        text = 'def sccSetoid (E : V → V → Prop) : Setoid V where\n  r := SameSCC E\n  iseqv := ⟨oldRefl,oldSymm,oldTrans⟩\n'
        result = setoid_proof_hole(text, lambda text: text)
        self.assertEqual(result, text.split('  iseqv :=', 1)[0]+'  iseqv := by sorry\n')

    def test_non_setoid_field_cannot_be_erased(self):
        with self.assertRaises(AssertionError):
            setoid_proof_hole('def wrong : Payload where\n  r := 1\n  iseqv := 7\n', lambda text: text)

    def test_nested_computed_constructor_component_is_unchanged(self):
        text = 'def value : Subtype P :=\n  ⟨f (g (a,b)) [x,y], by exact proof⟩\n'
        result, digest = final_constructor_proof_hole(text, lambda text: text)
        self.assertEqual(result, 'def value : Subtype P :=\n  ⟨f (g (a,b)) [x,y], by sorry⟩\n')
        self.assertEqual(len(digest), 64)

    def test_three_field_data_constructor_is_rejected(self):
        with self.assertRaises(AssertionError):
            final_constructor_proof_hole('def value : Data := ⟨first,proof,computed⟩\n', lambda text: text)

    def test_missing_compiler_proposition_evidence_is_rejected(self):
        owner = 'ReducibleFlow.Formal.sccSetoid'
        selected = {owner: {'kind': 'def', 'text': 'def sccSetoid : Setoid V where\n  r := R\n  iseqv := p\n'}}
        with self.assertRaises(AssertionError):
            apply_repairs(selected, {owner: {'kind': 'definition', 'source_module': 'SCCQuotient'}}, {}, lambda text: text)

    def test_unapproved_computation_is_not_touched(self):
        owner = 'ReducibleFlow.Statement.unrelatedAlgorithm'
        text = 'def unrelatedAlgorithm : Nat := expensiveComputation 42\n'
        selected = {owner: {'kind': 'def', 'text': text}}
        log = apply_repairs(selected, {owner: {'kind': 'definition'}}, {}, lambda text: text)
        self.assertEqual(log, [])
        self.assertEqual(selected[owner]['text'], text)

    def test_arrow_repair_is_narrow_and_records_no_omission(self):
        owner = 'ReducibleFlow.Formal.ElectionOriginalUniqueEntryEdge'
        text = 'def ElectionOriginalUniqueEntryEdge : Prop := ∀ other, p other→other=edge\n'
        selected = {owner: {'kind': 'def', 'text': text}}
        log = apply_repairs(selected, {}, {}, lambda text: text)
        self.assertEqual(selected[owner]['text'], text.replace('→other', '→ other'))
        self.assertEqual(len(log), 1)
        self.assertEqual(log[0]['kind'], 'Native plain-arrow lexical disambiguation')


if __name__ == '__main__':
    unittest.main()
