Equivariant region and endpoint counts -- verified partial interface
==================================================================

Status and scope
----------------
regions/RegionChallenge.lean is 823 physical lines / 43,909 bytes. It imports
only canonical Mathlib/core and is compiled independently of its Solution.
The pinned official Comparator, Lean default kernel and NanoDa all PASS.
Thirty-five theorem targets include the full six-table profile core, rooted
Burnside counts and both exit variants. Twelve proof-bearing representation
constructors are fixed by thirteen exhaustive computational-field equations.
The separate computational-hole and evaluator-data-closure audits PASS.

This is a verified mathematical fragment, NOT a whole-paper Challenge or a
public-commit CI report. The 995-line labeled/structural candidate is separate;
the two have not been combined under the 1,000-line / 100-KiB cap. All 74
original proofs, their frozen receipts and the release-root control remain
unchanged. No OEIS value, Python enumeration or manuscript theorem changed.

Content
-------
The profile core in PROFILE_README.txt is retained. compiledCycleTable is a
zero-seeded finite reference evaluator with strict mass/stage decrease, not
a count oracle. Its fixed-header output is the ordinary cardinality of the
actual invariant loopless strongly connected graphs with a valid fixed root.
Private mass N means N vertices PLUS one distinguished root.

OrbitModels and OrbitPackages connect the same compiled table to four
entry-preserving families: rooted reducible graphs with or without loops,
loopless source-rooted graphs, and loopless strong-rooted graphs. The rooted
formula sums every strong-root cycle selection with exact binomial weights
and the reachable sum of the complementary vertices. The Burnside numerator
uses explicit integer-partition vectors and the literal class weight
N! / product_i(m_i! i^m_i). The denominator is (n-1)!, and its divisibility
is proved for every size. The theorem counts actual isomorphism quotients.

EndpointModels and EndpointPackages provide both source/sink and rooted-exit
families, each with and without loops. The two zero-seeded co-reaching
evaluators share the compiled reachable callback. The real exit remains in
the pointed co-reaching part and pool. Recursion is on the number of private
vertices; growing feeder pools do not undermine termination. The empty
middle forces the source-to-sink edge and gives exactly one, not two; a
nonempty middle makes that edge optional. Both marked endpoints are omitted
from the outer partition, giving denominator (n-2)! when endpoints differ.
An exact numerator = quotient-cardinality times factorial identity precedes
division, so integrality is not assumed. The endpoint loop factors exclude
the source and sink where their diagonal edges are forbidden.

The actual computations contain no graph-count function, Nat.card or
Classical.choice in their data closure. Those operations occur only in the
independent mathematical specification and correctness proofs. All nine
model/proof modules are source-bound by retained verification reports.

This is normalization and exposure of existing proven mathematics, NOT a
new faster enumeration algorithm. Fuel bounds measure dependency depth;
they are not polynomial operation or wall-clock bounds. The separate
labeled candidate retains its precise arithmetic and bit-cost theorem.

Exactness controls
------------------
The native zero/one/power instance scope from PROFILE_README.txt is retained.
Factorial and the partition-vector type originate in different native
modules. In a single file Lean would share Factorial's match helper with
the vector definition, producing a different kernel constant. A local
bootstrap.genMatcherCode option isolates that cache key; the generated
kernel values match the native sources. The checker is unchanged. There
is no new arbitrary count/program definition exemption.

The generator selects exact kernel dependencies, uses native source bodies
and includes the source-level isomorphism-equivalence proof heads. Orphan
doc comments belonging to unselected declarations are removed; mathematical
definitions are not minified. Proofs are supplied only by RegionSolution.

Reproduction
------------
Use the repository's guarded local Python runner. From this directory:

  python build_region_fragment.py --formal ../..
  python validate_region_receipts.py --formal ../..
  python test_region_receipts.py --formal ../..

The last command accepts the genuine reports and rejects ten stale,
failing, missing-replay, oracle-audit and completion-overclaim mutations.
Remote drivers enforce the existing hard RAM/no-swap/task caps and serialize
compilers. Only current reports were retrieved, not exports or build caches.

Remaining step-2 work
--------------------
The whole-paper one-entry target remains OPEN. The compact region interface
does not separately expose every intermediate population interpretation or
the full single-block orbit-transfer bijection. It does not yet include the
equivariant source-election assembly, all-valid finite-state cycle-index and
derangement producer, equivariant inverse forests/determinants, or refined
marked/focus/tower/layered counting algorithms and grouped mass evaluation.
These still need a shared mathematical formulation and combined exact
verification with the labeled/structural content under the single cap.
The illustrative eleven-state compression remains conditional. No result
has been omitted from the intended first entry, and no impossibility of the
authorized single-entry scope has been proved. No push or submission made.
