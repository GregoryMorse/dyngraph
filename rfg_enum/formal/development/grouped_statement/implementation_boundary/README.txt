AUTHORIZED IMPLEMENTATION-LAW SEPARATION (2026-11-05)
==================================================

Scope
-----
The author explicitly approved moving internal cache/fuel and row-encoding
laws into supporting audits, while retaining every graph-counting result,
mathematical recurrence and advertised algorithm/complexity theorem in the
independent Challenge. No original proof, source model or public Python
program is removed or changed.

Nine original fields are separated:
  layerSieve:      sourceRows
  plainTransfer:   recurrence, fuel, smaller
  refinedTransfer: recurrence, fuel, smaller
  recursiveLevels: fuel
  closedTowers:    fuel

The plain/refined fields named "recurrence" express fixed points on valid
internal caches. Their proofs remain in support. The public contracts now
state the initial and successor equations of the literal finite iterations,
as well as the complete original physical graph-count root identities.
Their numeric step/fuel/value definitions remain explicit computational
bodies in Challenge, not unspecified algorithms. The physically decreasing
recursive-level and tower recurrences, their strict child-size laws, graph
counts, named/root coefficients and exact divisions remain public unchanged.
The nine fields are not nine omitted mathematical results.

Preservation and evidence
-------------------------
The generator copies every original field verbatim to exactly one side.
All 24 top-level mathematical subjects remain, with only five nested contract
types replaced. All 36 prior principal roots remain, with one package rename.
Five local equivalences and a complete 24-field equivalence prove:

  original contract <-> principal mathematical contract AND supporting laws.

The reverse proof reconstructs each original field from that pair; it does
not simply invoke an already true original package. The principal contract
ALONE is not claimed equivalent to the original contract. The two newly
explicit iteration equations for each of the plain/refined engines follow
directly by reduction of the existing definitions.

COMPILATION.json binds the five new model/package/inspector files to their
passing serial Lean 4.35.0-rc3 build. SUPPORT_DEPENDENCIES.json audits all
seven supporting/reconstruction roots and their transitive axioms. The
separate principal report is mathematical_statistics/STATEMENT_DEPENDENCIES.json.
Only propext, Classical.choice and Quot.sound are permitted. The initial
quantifier-introduction proof-script failure is retained as a failure, not
relabeled as a pass.

mathematical_statistics/ contains the literal generated independent subject,
its standalone compile and computational-hole audit. VALIDATION.json binds
those reports and their exact inputs. These are development checks, NOT an
official whole-subject Comparator/NanoDa acceptance or a fresh CI result.

Measured result and remaining work
----------------------------------
The new complete statistics draft is 5156 physical lines / 258753 bytes,
versus the previous 5228 / 264530 control: 72 fewer lines and 5777 fewer bytes.
It remains far above BOTH 1000 lines and 100 KiB. No cap bypass, minification,
fourth entry, release migration or whole-paper completion is claimed.
The complete one-entry union was subsequently rebuilt and independently
measured at 6457 lines / 320963 bytes; see mathematical_principal/VALIDATION.json.
Do not obtain that measurement by subtracting component savings.

All 74 original proof obligations stay closed. The earlier independent
97-root partition (41 principal, 56 supporting) is unchanged; these seven
additional support roots are not silently folded into its frozen counts.
The separate monorepo checkout-size gate also remains open. No other project
is modified and no push, CI dispatch, submission or server cleanup is done.

Reproduction (small local source/receipt checks; Lean runs capped on server)
-------------------------------------------------------------------------
  python -B build_implementation_boundary.py
  python -B -m unittest test_implementation_boundary
  python -B validate_implementation_boundary.py
  python -B -m unittest test_implementation_boundary_evidence

Generation flags are deliberately not verification receipts. A regenerated
source invalidates mismatching receipts; never copy old pass flags forward.
