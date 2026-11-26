"""Exact-type and unchanged-data guards for the v8 proof-certificate repair."""
import unittest
from build_program_interface_v8 import native_sigma_certificate
from proof_port_repairs import digest


SOURCE = '''def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)
  complete := fun value => mem_listSigma.mpr
    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩
'''


class NativeSigmaPortTests(unittest.TestCase):
    def test_same_data_exact_native_certificate(self):
        repaired, data = native_sigma_certificate(SOURCE)
        self.assertEqual(data,digest(SOURCE.partition('  nodup :=')[0]))
        self.assertEqual(repaired,SOURCE)
        self.assertIn('listSigma_nodup first.nodup',repaired)
        self.assertIn('complete := fun value => mem_listSigma.mpr',repaired)

    def test_no_complete_field_rejected(self):
        with self.assertRaises(AssertionError):
            native_sigma_certificate(SOURCE.replace('  complete := fun value => mem_listSigma.mpr\n',''))

    def test_duplicate_complete_field_rejected(self):
        with self.assertRaises(AssertionError):
            native_sigma_certificate(SOURCE+'  complete := fun value => mem_listSigma.mpr\n')

    def test_nonproof_suffix_rejected(self):
        with self.assertRaises(AssertionError):
            native_sigma_certificate(SOURCE+'def unrelated := 7\n')


if __name__ == '__main__':
    unittest.main()
