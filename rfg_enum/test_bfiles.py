"""Fast nonenumerating regression tests for OEIS b-file safety."""
import contextlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile
from unittest.mock import patch

from rfg_enum import core
from rfg_enum.bfile_campaign import PRIORITY, budget_ceilings, pooled_group_budgets, read_pairs, render_bfile
from rfg_enum.install_bfile_results import data_window, updated_core


class BFileTests(unittest.TestCase):
    def test_pooled_hours_cover_each_sequence_once(self):
        budgets = pooled_group_budgets()
        self.assertEqual(sum(budgets.values()), 37 * 3600)
        self.assertEqual(budgets["priority_reducible_unlabeled"], 8 * 3600)
        self.assertEqual(budgets["selfcores"], 3600)
        self.assertEqual(budgets["unlabeled_uee"], 3600)
        self.assertEqual(budgets["unlabeled_all_valid"], 3600)
        self.assertEqual(budgets["unlabeled_elections_some"], 7200)
        self.assertEqual(budgets["unlabeled_elections_every"], 7200)
        self.assertEqual(budgets["everywhere_closed_series"], 14400)

    def test_old_mixed_backend_time_is_deducted_once(self):
        budgets = pooled_group_budgets(spent={"unlabeled_species": 600, "everywhere": 1200})
        self.assertEqual(budgets["unlabeled_uee"], 3300)
        self.assertEqual(budgets["unlabeled_all_valid"], 3300)
        self.assertEqual(budgets["everywhere_closed_series"], 13600)
        self.assertEqual(budgets["labeled_flat_strong"], 3400)
        self.assertEqual(budgets["labeled_elections_every"], 3400)
        self.assertEqual(sum(budgets.values()), 37 * 3600 - 1800)

    def test_prior_time_and_selected_sequences_are_accounted_for(self):
        budgets = pooled_group_budgets(spent={"priority_reducible_unlabeled": 7200})
        self.assertEqual(budgets["priority_reducible_unlabeled"], 6 * 3600)
        self.assertEqual(pooled_group_budgets(keys=PRIORITY), {"priority_reducible_unlabeled": 3600})
        self.assertEqual(pooled_group_budgets(keys=PRIORITY, spent={"priority_reducible_unlabeled": 4000}),
                         {"priority_reducible_unlabeled": 0})
        self.assertEqual(pooled_group_budgets(only="labeled_two"), {"labeled_two": 3600})

    def test_invalid_prior_time_receipts_are_rejected(self):
        for receipt in ({"unknown": 0}, {"selfcores": -1}, {"selfcores": float("inf")}, {"selfcores": True}):
            with self.assertRaises(ValueError):
                pooled_group_budgets(spent=receipt)

    def test_longer_budget_is_reserved_for_A399674_alone(self):
        self.assertEqual(budget_ceilings(PRIORITY), (7200, 3600))
        for keys in (None, "", "unlabeled_reducible_strong", PRIORITY + ",unlabeled_reducible_strong"):
            self.assertEqual(budget_ceilings(keys), (3600, 1800))

    def proposal(self):
        return dict(key="test", offset=1, nterms=3, bterms=3, oeis_id="A123456",
                    fn=lambda n: (_ for _ in ()).throw(AssertionError("implicit enumeration")))

    def write(self, directory, values=(1, 2, 3), proposal=None, selector=None):
        p = proposal or self.proposal()
        data = json.dumps({"families": {"test": {"offset": 1, "terms": list(values)}}})
        real_open = open
        def fake_open(path, *args, **kwargs):
            if str(path).endswith("sequence_data.json"):
                return io.StringIO(data)
            return real_open(path, *args, **kwargs)
        with patch.object(core, "OEIS_PROPOSALS", [p]), patch("builtins.open", fake_open), contextlib.redirect_stdout(io.StringIO()):
            core.write_oeis_bfiles(directory, keys=selector)

    def test_assigned_name_alias_ascii_lf(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)
            self.write(path)
            payload = (path / "b123456.txt").read_bytes()
            self.assertEqual(payload, b"1 1\n2 2\n3 3\n\n")
            self.assertEqual(payload, (path / "b_test.txt").read_bytes())
            self.assertEqual(read_pairs(path / "b123456.txt"), [(1, 1), (2, 2), (3, 3)])

    def test_writer_accepts_oeis_number(self):
        with tempfile.TemporaryDirectory() as name:
            self.write(name, selector="A123456")
            self.assertEqual((Path(name) / "b123456.txt").read_bytes(), b"1 1\n2 2\n3 3\n\n")

    def test_number_and_key_resolve_the_same_entry_and_limits(self):
        key = "unlabeled_reducible_cfgs_single_sink_loops"
        proposal = core._proposal_by_key(key)
        self.assertIs(core._proposal_by_key("A399674"), proposal)
        self.assertIs(core._proposal_by_key("a399674"), proposal)
        first, second = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(first):
            core.print_oeis_term_limits("A399674")
        with contextlib.redirect_stdout(second):
            core.print_oeis_term_limits(key)
        self.assertEqual(first.getvalue(), second.getvalue())
        self.assertIn("A399674", first.getvalue())
        self.assertIn("b399674.txt", first.getvalue())
        self.assertNotIn(key, first.getvalue())
        self.assertEqual(core.oeis_program_text("A399674"), core.oeis_program_text(key))
        self.assertEqual(core.oeis_formal_status("A399674"), core.oeis_formal_status(key))

    def test_never_shorten_either_alias(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)
            (path / "b123456.txt").write_bytes(b"1 1\n2 2\n3 3\n4 4\n\n")
            with self.assertRaisesRegex(ValueError, "shorten"):
                self.write(path)
            self.assertFalse((path / "b_test.txt").exists())

    def test_prefix_conflict_is_not_overwritten(self):
        with tempfile.TemporaryDirectory() as name:
            path = Path(name)
            (path / "b_test.txt").write_bytes(b"1 9\n")
            with self.assertRaises(ValueError):
                self.write(path)
            self.assertEqual((path / "b_test.txt").read_bytes(), b"1 9\n")

    def test_missing_cache_never_calls_generator(self):
        with tempfile.TemporaryDirectory() as name:
            with self.assertRaisesRegex(ValueError, "cached"):
                self.write(name, values=(1, 2))

    def test_digit_limit(self):
        with tempfile.TemporaryDirectory() as name:
            with self.assertRaisesRegex(ValueError, "digit limit"):
                self.write(name, values=(1, 2, 10**990))

    def test_data_window_independent_of_bfile_depth(self):
        self.assertEqual(data_window([1, 2, 10**255]), (2, 4))
        self.assertGreater(len(render_bfile("test", self.proposal(), [1, 2, 10**255])), 260)

    def test_campaign_upload_contains_only_index_value_pairs(self):
        payload = render_bfile("internal_name_must_not_leak", self.proposal(), [1, 2, 3])
        self.assertEqual(payload, b"1 1\n2 2\n3 3\n\n")
        self.assertNotIn(b"#", payload)
        self.assertNotIn(b"rfg_enum", payload)
        self.assertNotIn(b"internal_name", payload)

    def test_generated_bfiles_are_exact_header_free_tables(self):
        families = core._oeis_cached_families()
        expected_names = set()
        with tempfile.TemporaryDirectory() as output:
            directory = Path(output)
            with contextlib.redirect_stdout(io.StringIO()):
                core.write_oeis_bfiles(directory)
            for p in core.OEIS_PROPOSALS:
                expected = render_bfile(p["key"], p, families[p["key"]]["terms"])
                names = [f"b_{p['key']}.txt", f"b{p['oeis_id'][1:]}.txt"]
                expected_names.update(names)
                for name in names:
                    with self.subTest(file=name):
                        actual = (directory / name).read_bytes()
                        self.assertEqual(actual, expected)
                        self.assertNotIn(b"#", actual)
                        self.assertNotIn(b"\r", actual)
                        actual.decode("ascii")
                        self.assertTrue(actual.endswith(b"\n\n"))
            self.assertEqual({path.name for path in directory.iterdir()}, expected_names)

    def test_zip_bfiles_match_clean_catalogue(self):
        root = Path(core.__file__).resolve().parents[1]
        families = core._oeis_cached_families()
        by_name = {f"b{p['oeis_id'][1:]}.txt" if p.get("oeis_id") else f"b_{p['key']}.txt": p
                   for p in core.OEIS_PROPOSALS}
        prefix = "rfge_supplement/rfg_enum/bfiles/"
        self.assertEqual(len(by_name), 37)
        for variant in ("slim", "full"):
            with self.subTest(archive=variant), zipfile.ZipFile(
                root / "artifacts" / f"rfge_supplement_{variant}.zip"
            ) as archive:
                entries = [name.removeprefix(prefix) for name in archive.namelist()
                           if name.startswith(prefix)]
                self.assertCountEqual(entries, list(by_name))
                for name, p in by_name.items():
                    actual = archive.read(prefix + name)
                    self.assertEqual(actual, render_bfile(p["key"], p, families[p["key"]]["terms"]))
                    self.assertNotIn(b"#", actual)

    def test_metadata_rewrite_does_not_change_counting_code(self):
        source = 'OEIS_PROPOSALS = [dict(key="test", offset=1, nterms=3, bterms=20)]\ndef count(n): return n*n\n'
        result = updated_core(source, {"test": {"nterms": 4, "bterms": 57}})
        self.assertIn("nterms=4, bterms=57", result)
        self.assertIn("def count(n): return n*n", result)

    def test_runtime_depth_policy_preserves_proof_record(self):
        source = 'OEIS_PROPOSALS = [dict(key="test", offset=1, nterms=3, bterms=20)]\ndef _configure_oeis_term_limits(): pass\n'
        self.assertEqual(updated_core(source, {"test": {"nterms": 4, "bterms": 57}}), source)

    def test_live_depths_match_full_cached_catalogue(self):
        families = core._oeis_cached_families()
        for p in core.OEIS_PROPOSALS:
            self.assertEqual(p["bterms"], len(families[p["key"]]["terms"]))
            self.assertEqual(p["nterms"], len(core._oeis_data_terms(p)[0]))


if __name__ == "__main__":
    unittest.main()
