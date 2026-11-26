"""Read-only positive/fail-closed tests for the additional 17 certificates."""
import copy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from rfg_enum import oeis_related_proofs as proof


class RelatedProofAcceptance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(__file__).resolve().parents[2]
        cls.formal = root / "rfg_enum/formal"
        cls.marker = json.loads((cls.formal / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
        cls.report = json.loads((cls.formal / cls.marker["evidence"] / "report.json").read_text())
        cls.backlog = json.loads((root / "rfg_enum/OEIS_COROLLARY_BACKLOG.json").read_text())

    def test_all_seventeen_and_final_joint_case(self):
        certificates = proof.verified_related_certificates(self.formal, self.marker, self.report, self.backlog)
        self.assertEqual(len(certificates), 17)
        self.assertEqual(certificates["A345258"]["offset"], 1)
        self.assertEqual(certificates["A345258"]["native"], "ReducibleFlow.Formal.A345258Native")

    def test_unexpected_axiom_rejected(self):
        report = copy.deepcopy(self.report)
        report["axiom_audit"]["unexpected_axioms"] = 1
        with self.assertRaises(AssertionError):
            proof.verified_related_certificates(self.formal, self.marker, report, self.backlog)

    def test_changed_proof_source_rejected(self):
        original = proof.file_digest

        def changed(path):
            return "0" * 64 if path.name == "OeisUnrestrictedDAGFixedCounts.lean" else original(path)

        with patch.object(proof, "file_digest", side_effect=changed), self.assertRaises(AssertionError):
            proof.verified_related_certificates(self.formal, self.marker, self.report, self.backlog)

    def test_changed_offset_rejected(self):
        backlog = copy.deepcopy(self.backlog)
        for group in backlog["candidate_groups"]:
            for row in group["entries"]:
                if row["id"] == "A345258":
                    row["offset"] = 0
        with self.assertRaises(AssertionError):
            proof.verified_related_certificates(self.formal, self.marker, self.report, backlog)

    def test_missing_native_declaration_rejected(self):
        original = proof.re.findall

        def without_final_native(pattern, text, *args):
            return [value for value in original(pattern, text, *args)
                    if value != "ReducibleFlow.Formal.A345258Native"]

        with patch.object(proof.re, "findall", side_effect=without_final_native), self.assertRaises(AssertionError):
            proof.verified_related_certificates(self.formal, self.marker, self.report, self.backlog)


if __name__ == "__main__":
    unittest.main()
