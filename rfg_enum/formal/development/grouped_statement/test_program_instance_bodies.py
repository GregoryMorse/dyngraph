"""Regression checks for computational instance preservation, without Lean."""
import unittest
from program_instance_bodies import classify_instance_body


class InstanceBodyTests(unittest.TestCase):
    def test_decidable_keeps_literal_body(self):
        source = 'instance decidableCell (p : Prop) : Decidable p := Classical.propDecidable p\n'
        value = {'kind': 'instance', 'text': 'instance decidableCell := by sorry\n',
            'original_text': source}
        result = classify_instance_body(value, 'definition')
        self.assertEqual(result['text'], source)
        self.assertEqual(result['kind'], 'computational_instance')
        self.assertEqual(value['kind'], 'instance')

    def test_proposition_instance_stays_proposition(self):
        value = {'kind': 'instance', 'text': 'instance finite : Finite Unit := by sorry\n',
            'original_text': 'instance finite : Finite Unit := by infer_instance\n'}
        self.assertEqual(classify_instance_body(value, 'other'), value)

    def test_ordinary_definition_unchanged(self):
        value = {'kind': 'def', 'text': 'def count : Nat := 0\n'}
        self.assertEqual(classify_instance_body(value, 'definition'), value)

    def test_missing_computational_body_rejected(self):
        with self.assertRaises(KeyError):
            classify_instance_body({'kind': 'instance', 'text': 'by sorry'}, 'definition')


if __name__ == '__main__':
    unittest.main()
