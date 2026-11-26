"""Small negative controls for diagnostic closure merging (no Lean execution)."""
from pathlib import Path
import json
import tempfile
import unittest

from measure_entry_layout import merge_for_measurement


class LayoutMergeTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="enum_layout_test_")
        self.root = Path(self.directory.name)
        self.addCleanup(self.directory.cleanup)
        self.name = "ReducibleFlow.Formal.example"
        (self.root / "Example.lean").write_text(
            "module\n@[expose] public section\nnamespace ReducibleFlow.Formal\n"
            "theorem example : True := by trivial\nend ReducibleFlow.Formal\n",
            encoding="utf-8")

    def report(self, filename, *, kind="theorem", module="Example", dependencies=None,
               permitted=True, whole=False, axiom="propext"):
        path = self.root / filename
        data = dict(permitted_axioms_only=permitted, whole_paper_complete=whole,
                    roots=[self.name], root_axioms=[dict(name=self.name, axioms=[axiom])],
                    declarations=[dict(name=self.name, kind=kind, source_module=module,
                                       dependencies=dependencies or ["True"])])
        path.write_text(json.dumps(data), encoding="utf-8")
        return path

    def test_identical_rows_and_roots_are_deduplicated(self):
        merged, changes = merge_for_measurement(
            [self.report("a.json"), self.report("b.json")], self.root)
        self.assertEqual(len(merged["declarations"]), 1)
        self.assertEqual(merged["roots"], [self.name])
        self.assertFalse(changes)
        self.assertFalse(merged["whole_paper_complete"])

    def test_root_sensitive_theorem_annotation_in_both_orders(self):
        theorem = self.report("a.json")
        other = self.report("b.json", kind="other")
        for reports in ([theorem, other], [other, theorem]):
            with self.subTest(reports=reports):
                merged, changes = merge_for_measurement(reports, self.root)
                self.assertEqual(merged["declarations"][0]["kind"], "theorem")
                self.assertEqual(changes, [self.name])

    def test_different_source_module_is_rejected(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json"),
                                   self.report("b.json", module="Different")], self.root)

    def test_different_dependencies_are_rejected(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json"),
                                   self.report("b.json", dependencies=["False"])], self.root)

    def test_computational_kind_conflict_is_rejected(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json"),
                                   self.report("b.json", kind="definition")], self.root)

    def test_source_must_really_declare_a_theorem(self):
        (self.root / "Example.lean").write_text(
            "module\ndef example : Nat := 0\n", encoding="utf-8")
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json"),
                                   self.report("b.json", kind="other")], self.root)

    def test_prohibited_axiom_is_rejected(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json", axiom="sorryAx")], self.root)

    def test_unverified_input_is_rejected(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json", permitted=False)], self.root)

    def test_complete_release_is_not_silently_relabelled(self):
        with self.assertRaises(AssertionError):
            merge_for_measurement([self.report("a.json", whole=True)], self.root)


if __name__ == "__main__":
    unittest.main()
