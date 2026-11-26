"""rfg_enum -- exact counting and enumeration of reducible flow graphs.

The full implementation lives in rfg_enum.core (one self-contained,
stdlib-only module: the single source of truth, kept whole so that the
verification harness always runs against exactly what is imported).  The
sibling modules are documented, curated views of the same code, one per
chapter of the companion paper "Exact Enumeration of Reducible Flow Graphs
and Root Elections":

  definitions            families, representations, baseline counts
  reducibility_oracles   T1/T2 and dominator-characterization oracles
  labeled_recurrence     the region decomposition system (R, S, W, exits)
  equivariant_recurrence orbit transfer + Burnside (unlabeled families)
  election_reducibility  root elections, two-color assembly
  all_valid              the everywhere-reducible kernel (SEM/SESE/V_all)
  some_valid             moments, cores, towers, trees of towers (V_some)
  enumeration            exhaustive and isomorph-free enumerators
  oeis                   the OEIS proposals and b-file writer
  verification           the 100-assertion harness

The package is intentionally NOT named `enum` -- a top-level package of
that name would shadow the Python standard library module `enum`.

Importing this package re-exports the whole core API; the repository-root
module `graph_enum` remains a compatibility shim for existing scripts.
"""
from . import core
from .core import *          # noqa: F401,F403  (public API)
