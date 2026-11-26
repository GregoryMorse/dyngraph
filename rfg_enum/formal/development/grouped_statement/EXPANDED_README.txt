EXPANDED INDEPENDENT MATHEMATICAL INTERFACE
==========================================

Status and scope
----------------
expanded/ is the current partial candidate for the single whole-paper
Palomar statement. It is not the release Challenge and is not a completed
whole-paper interface. Its 13 theorem packages are not 13 of the 14 principal
families: several families span multiple packages, and others remain absent.
The original 74 mathematical obligations and frozen proofs are unchanged.

The combined Challenge has 839 physical lines and 50,429 bytes. It imports
only canonical Mathlib. Exact core Comparator, Lean's default kernel and
bundled NanoDa accept its 32 theorem targets and seven constrained definition
targets. The solution proofs use only the three permitted standard axioms.
The independent scan reports no computational holes. Deliberate theorem holes
and proof fields in the Challenge are discharged by the paired Solution.

Mathematical content added to the earlier eight packages
-------------------------------------------------------
mass_package: ordinary finite sums over actual strong graphs having a valid
header, with outdegree weights. The inverse-contraction expansion is explicit
over partitions and retained subsets. Nonzero quotient calls decrease vertex
count; singleton and unit-weight boundaries are included. This exposes the
ungrouped subset version of the mass recurrence, not the optimized K_B cache.

protected_package: the two-fixed-root expansion, with explicit restrictions
on the retained root in each partition block and graph-defined terminal mass.
fan_package independently closes that terminal mass. Its factorial endpoint
factor is expanded in fanEndpoint; only smaller anchored subsets occur in
recursive predecessor-mass calls. Summing the predecessor distribution gives
the terminal total. Thus terminalMass is not left as an evaluation oracle.

geometry_package: unique unpointed contraction normal form; hierarchy and
canonical region assembly; safe edge changes; return decomposition; SESE
unique exit and peel; strong-fiber quotient/unquotient; flat SEM; return
deletion; the unique-return obstruction; and both component-election
characterizations. All statements quantify over every finite carrier Fin n.

uee_package: actual rooted/unrooted unique-entry-edge isomorphism classes,
the rooted Euler/sequence equation and unrooted totient-log equation, together
with uniqueness of their all-order rational-series solution. The nonempty
unrooted convention and the root-fixing isomorphism relation are explicit.

Exact matching and definition constraints
----------------------------------------
All mathematical definitions have literal displayed bodies. Seven definitions
are selected separately because elaboration can change generated matcher or
proof-helper names. CONSTRAINED_IMPLEMENTATIONS.json lists their exhaustive
equations: four return-edge cases; both block-vertex cases; the merge and
discrete partition relations; graph isomorphism for UEE classes; and the zero
and successor equations for quotient/log series. No definition is arbitrary
and no coefficient/counting algorithm is silently replaced by a free oracle.
Named finiteness instances avoid context-dependent private proof reuse.

The local driver also checks the expected Challenge hash and physical size
before compiling. This rejects accidentally verifying an old input in the
server's root while uploading a newer file only to a staging subdirectory.

Evidence and reproduction
-------------------------
Use the environment documented in README.txt: Lean 4.35.0-rc3, canonical
Mathlib c55e6e786f49471c72fbddbec5415808896aec1e and the previously verified
native enumeration library. The new bridge sources are compiled serially.
The reports bind those sources by SHA-256 and record hard cgroup limits.
No proof exports, build caches, compiler intermediates or remote source
checkpoints are part of this directory. This diagnostic environment is not
a fresh public-commit CI build.

  python build_expanded_fragment.py
  python validate_expanded_receipts.py
  python test_expanded_receipts.py

Use the required memory_exec.py guard for local verification. The server
drivers verify_extension.py, verify_expanded.py and run_expanded_data_audit.py
check their hard resource limits and refuse an uncapped environment.

Still required for step 2
------------------------
* The explicit constructive arithmetic/operand/bit-cost interface.
* Equivariant profile recurrences and exact Burnside rooted/exit counts.
* Equivariant election assembly.
* All-valid cycle-index counting, its finite-state/eleven-state species and
  the one-pass derangement evaluator (recognition alone is not counting).
* Equivariant inverse forests/determinants and unlabeled some-election counts.
* The refined marked/focus/tower/layered all-order distribution algorithms.
* Combined faithful exposure of the above, still under the Challenge limits,
  followed by exact comparison, both kernels and controlled root migration.

These are not equal-sized rounds, and the remaining 161 lines are not evidence
that all remaining content will fit without further mathematical abstraction.
No claim of impossibility or need to split the paper has been established.
One manuscript and one all-principal registry entry remain the authorized goal.
Monorepo policy checks and exact-public-commit full CI are separate final gates.
No push, workflow dispatch, submission or registration has been performed.
