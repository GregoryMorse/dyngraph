"""Positive and fail-closed tests of the unlabeled OEIS certificate adapter.

No sequences are evaluated and no Lean compilation is launched. Run through
the repository's guarded memory runner.
"""
from __future__ import annotations

import ast
import copy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from rfg_enum.core import OEIS_PROPOSALS
from rfg_enum import oeis_unlabeled_program_proofs as proof


class UnlabeledProofAcceptance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.formal = Path(__file__).resolve().parents[2] / "rfg_enum/formal"
        cls.marker = json.loads((cls.formal / "REMOTE_CHECKPOINT.json").read_text(encoding="utf-8-sig"))
        cls.report = json.loads((cls.formal / cls.marker["evidence"] / "report.json").read_text())
        cls.programs = proof.verified_unlabeled_programs(cls.formal, cls.marker, cls.report)

    def families(self, proposals=OEIS_PROPOSALS):
        return proof.verified_unlabeled_family_certificates(
            self.formal, self.marker, self.report, proposals, self.programs)

    def test_real_two_programs_and_six_exact_interfaces(self):
        self.assertEqual(set(self.programs), set(proof.PROGRAMS))
        self.assertEqual(set(self.families()), set(proof.FAMILIES))
        self.assertEqual([self.programs[name]["definitions_reviewed"] for name in proof.PROGRAMS], [63, 26])

    def test_unexpected_axiom_rejected(self):
        report = copy.deepcopy(self.report)
        report["axiom_audit"]["unexpected_axioms"] = 1
        with self.assertRaises(AssertionError):
            proof.verified_unlabeled_programs(self.formal, self.marker, report)

    def test_changed_kernel_source_digest_rejected(self):
        report = copy.deepcopy(self.report)
        report["source_sha256"]["ElectionSharedPartsNativeRuntime"] = "0" * 64
        with self.assertRaises(AssertionError):
            proof.verified_unlabeled_programs(self.formal, self.marker, report)

    def test_changed_program_bytes_rejected(self):
        original_digest = proof.file_digest

        def changed(path):
            return "0" * 64 if path.name == "unlabeled_reducible_elections.py" else original_digest(path)

        with patch.object(proof, "file_digest", side_effect=changed), self.assertRaises(AssertionError):
            proof.verified_unlabeled_programs(self.formal, self.marker, self.report)

    def test_unpinned_certificate_rejected(self):
        original_digest = proof.file_digest

        def changed(path):
            return "0" * 64 if path.name == "UNLABELED_ELECTION_PROGRAM_CERTIFICATE.json" else original_digest(path)

        with patch.object(proof, "file_digest", side_effect=changed), self.assertRaises(AssertionError):
            proof.verified_unlabeled_programs(self.formal, self.marker, self.report)

    def test_only_identical_immutable_reassignments_normalized(self):
        for text, expected in (("x=(1, 'a'); x=(1, 'a')", 1),
                               ("x={}; x={}", 2), ("x=f(); x=f()", 2),
                               ("x=1; x=2", 2)):
            with self.subTest(text=text):
                self.assertEqual(len(proof.remove_identical_immutable_reassignments(ast.parse(text).body)), expected)

    def test_catalogue_body_drift_rejected(self):
        original_parse = ast.parse
        core_path = self.formal.parents[1] / "rfg_enum/core.py"
        core_text = core_path.read_text(encoding="utf-8")

        def changed(source, *args, **kwargs):
            tree = original_parse(source, *args, **kwargs)
            if source == core_text:
                node = next(n for n in tree.body if isinstance(n, ast.FunctionDef)
                            and n.name == "count_nonisomorphic_by_burnside")
                node.body.append(ast.Pass())
            return tree

        with patch.object(proof.ast, "parse", side_effect=changed), self.assertRaises(AssertionError):
            self.families()

    def test_changed_offset_or_name_or_assignment_rejected(self):
        for field, value in (("offset", 0), ("name", "A different graph family"), ("oeis_id", "A999999")):
            with self.subTest(field=field):
                proposals = [dict(row) for row in OEIS_PROPOSALS]
                row = next(p for p in proposals if p["key"] == "unlabeled_strong_uee")
                row[field] = value
                with self.assertRaises(AssertionError):
                    self.families(proposals)


if __name__ == "__main__":
    unittest.main()
