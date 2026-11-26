"""Operation counts of the irreducible artifact's two random suites (M11, `irred:inline:real_random_evidence`).

Wraps the sequence drivers of `lnf_verify` without changing them: every `_lnf_seq_add` / `_lnf_seq_rem` call is one
oracle-checked operation (the driver checks after each).  Prints the counts the paper quotes as approximations
(`~37,000` arbitrary-order, `~22,000` interleaved).  Run from the repository root:

    python lnf/audit/count_irred_suites.py
"""
import pathlib
import sys

_root = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_root))
sys.path.insert(0, str(_root / "lnf"))
import lnf_verify as v  # noqa: E402

counts = {"add": 0, "rem": 0}
_add, _rem = v._lnf_seq_add, v._lnf_seq_rem


def add(*a, **k):
  counts["add"] += 1
  return _add(*a, **k)


def rem(*a, **k):
  counts["rem"] += 1
  return _rem(*a, **k)


v._lnf_seq_add, v._lnf_seq_rem = add, rem

for name, fn in (("arbitrary-order deletions (1000 graphs, n=10, seed 0)", v.verify_dyn_irreducible_lnf_ordered),
                 ("interleaved updates (100 seeds x 300 steps, n<=9)", v.verify_dyn_irreducible_lnf_interleaved)):
  counts["add"] = counts["rem"] = 0
  fn(None)
  print("%s: %d insertions + %d deletions = %d oracle-checked operations" %
        (name, counts["add"], counts["rem"], counts["add"] + counts["rem"]), flush=True)
