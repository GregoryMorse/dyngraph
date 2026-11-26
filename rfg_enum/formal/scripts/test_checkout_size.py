"""Small metadata-only fixtures for the actual-checkout release guard."""
from collections import Counter
from contextlib import redirect_stdout
import io
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import check_checkout_size as check


class CheckoutSizeTests(unittest.TestCase):
    def test_junction_detection_is_independent_of_python_platform_helpers(self):
        self.assertTrue(check.is_junction(SimpleNamespace(st_reparse_tag=0xA0000003)))
        self.assertFalse(check.is_junction(SimpleNamespace(st_reparse_tag=0xA000000C)))
        self.assertFalse(check.is_junction(SimpleNamespace()))

    def test_exact_boundary_and_one_byte_over(self):
        self.assertTrue(check.summary(check.LIMIT,1,0,Counter())['fits_checkout_size_envelope'])
        bad = check.summary(check.LIMIT+1,1,0,Counter())
        self.assertFalse(bad['fits_checkout_size_envelope'])
        self.assertEqual(bad['over_limit_by_bytes'],1)

    def test_enforced_cli_exits_nonzero_for_an_oversized_checkout(self):
        result = check.summary(check.LIMIT+1,1,0,Counter())
        with patch.object(check,'measure',return_value=result), \
                patch('sys.argv',['checkout-size','--root','fixture','--enforce']), \
                redirect_stdout(io.StringIO()):
            self.assertEqual(check.main(),1)

    def test_every_regular_file_counts_including_ignored_and_nested_git(self):
        with tempfile.TemporaryDirectory(prefix='enum-checkout-size-') as temporary:
            root = Path(temporary)
            (root/'.git').mkdir()
            (root/'.git'/'objects').write_bytes(b'not counted')
            (root/'.gitignore').write_bytes(b'cache\n')
            (root/'cache').mkdir()
            (root/'cache'/'result.zip').write_bytes(b'12345')
            (root/'nested').mkdir()
            (root/'nested'/'.git').write_bytes(b'123')
            result = check.measure(root)
            self.assertEqual(result['regular_file_bytes'],6+5+3)
            self.assertEqual(result['regular_files'],3)
            self.assertTrue(result['complete_metadata_scan'])
            self.assertFalse(result['input_cleanliness_verified'])
            self.assertFalse(result['repository_modified'])

    def test_links_are_not_followed(self):
        with tempfile.TemporaryDirectory(prefix='enum-checkout-links-') as temporary:
            root = Path(temporary)/'checkout'
            root.mkdir()
            outside = Path(temporary)/'outside'
            outside.mkdir()
            (outside/'private').write_bytes(b'not part of checkout')
            try:
                (root/'link').symlink_to(outside,target_is_directory=True)
            except OSError:
                self.skipTest('Creating symlinks is not permitted by this Windows account.')
            result = check.measure(root)
            self.assertEqual(result['excluded_links'],1)
            self.assertEqual(result['regular_files'],0)

    def test_scan_error_is_not_treated_as_an_empty_or_passing_subtree(self):
        with tempfile.TemporaryDirectory(prefix='enum-checkout-error-') as temporary:
            with patch.object(check.os,'scandir',side_effect=PermissionError('fixture')):
                with self.assertRaises(PermissionError):
                    check.measure(Path(temporary))

    def test_root_must_be_a_directory(self):
        with tempfile.TemporaryDirectory(prefix='enum-checkout-root-') as temporary:
            path = Path(temporary)/'not-a-directory'
            path.write_bytes(b'x')
            with self.assertRaises(ValueError):
                check.measure(path)


if __name__=='__main__':
    unittest.main()
