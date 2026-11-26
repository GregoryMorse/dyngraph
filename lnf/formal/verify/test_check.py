"""Regression checks for the audit comment scanner's trust boundary."""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import unittest
from check import lean_code

class CommentScannerTests(unittest.TestCase):
    def test_line_marker_inside_block_does_not_hide_closer(self):
        self.assertEqual(lean_code('/- Hecht--Ullman -/theorem t'), '  theorem t')

    def test_nested_block_comments(self):
        self.assertEqual(lean_code('/- a /- inner -/ b -/theorem t'), '    theorem t')

    def test_block_marker_inside_line_is_ordinary_comment_text(self):
        self.assertEqual(lean_code('-- /- not nested\ntheorem t'), ' \ntheorem t')

    def test_preserves_lines_and_checks_live_code(self):
        result = lean_code('/- ignore\n\nsorry -/axiom live : True')
        self.assertEqual(result.count('\n'), 2)
        self.assertNotIn('sorry', result)
        self.assertIn('axiom live', result)

    def test_unclosed_block_rejected(self):
        with self.assertRaises(ValueError):
            lean_code('/- unclosed')

if __name__ == '__main__':
    unittest.main()
