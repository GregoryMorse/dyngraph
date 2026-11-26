FINITE-SUPPORT / CHARACTERIZATION EXPERIMENT -- 2026-11-05
=========================================================

FOLLOW-UP: the concrete all-cutoff nine-operand uniqueness proof is now
closed, including tree/marked/block contraction and positive cycle letters.
See stock_characterized/README.txt and its source-bound VALIDATION.json.
The follow-up's 276-line cycle component passes the official exact checker
and both kernels. Its complete structural candidate is still over the cap
and has NOT replaced the primary layout. The measurements/receipts below
describe the original representation-only pilot, not the follow-up proof.

Outcome, including the negative size measurement
-------------------------------------------------
The entire existing cycle producer now has an explicit finite-support
representation, CycleStock = List Nat ->_0 Rat. Every one of its nine
operands has the same value for EVERY rational observation, at EVERY cutoff.
The observation map is injective. No word-order quotient or claim that
arbitrary nonlinear functionals have finite realizations is made.

The full eight-equation predicate agrees for every finite stock tuple.
StockCardinalCycleSpecification is equivalent in both directions to the
complete existing CardinalCycleSpecification, with all finite actions,
empty/overflow cases and physical coefficient normalizations retained.
StockStructureSpecification retains all eleven structural principal fields;
its whole-contract equivalence to CardinalStructureSpecification is proved.

The actual source measurements are:
  finite-stock cycle component:       293 lines / 11972 bytes;
  complete structural pilot:         1455 lines / 65076 bytes;
  current complete structural draft: 1372 lines / 61113 bytes.

The pilot is larger by 83 lines / 3963 bytes. It is NOT a compression result
and has NOT replaced the current proposed layout. The 293-line component is
not another proposed registry entry or a whole-paper result. The existing
74 proofs, principal coverage, Python/OEIS values and private manuscript are
unchanged. Step 2 remains open.

What is actually proved and checked
------------------------------------
CycleStockModels.lean fixes every arithmetic operation and the full concrete
three-stage producer. It takes a cutoff, not a graph-count evaluator.
CycleStockObservation/Operations/Producer prove the complete observation
bridge, including finite sums, scaling, product, powers, exponential, Adams,
SET, prefix, composition and all iteration schedules. CycleStockPackages
proves the full cardinal contract equivalence and normalized coefficient law.

The native source set and twenty supporting roots compile and pass their
full proof-axiom audits under Lean 4.35.0-rc3. Both generated standalone
statements compile and pass actual computational-hole audits. Version 7 adds
ONLY the canonical Mathlib.Data.Finsupp.Basic import to the frozen emitter;
no target, body, size gate or data-hole rule is relaxed.

No official Comparator/NanoDa acceptance is claimed for either experiment.
The complete structural pilot is over the hard line cap. Its source/data
checks are development diagnostics, not cap-bypassed final acceptance.

Characterization safeguard -- NOT a paper/Python erratum
---------------------------------------------------------
The original eight equations do not mention the stored intermediate product.
There are therefore two different nine-field records satisfying all eight:
change only product to zero or to the empty-word unit. This is proved by
stock_eight_equations_not_unique. It refutes uniqueness of the WHOLE RECORD
from those eight equations alone, NOT determination of the counted output.
The existing concrete producer already fixes its product correctly, and
stock_product_evaluation proves that unchanged fact. A future uniquely
characterized record must add that bookkeeping law or explicitly project
away the irrelevant field while retaining its supporting proof.

Finite-contraction groundwork
-------------------------------
FiniteContraction proves a precise supporting principle: for a base-trivial
filtration with one-step contraction and separation at horizon N, exactly N
iterations give the unique fixed point and every later iterate is equal.
It does not supply an unspecified arithmetic operator or assume that the
actual nonlinear cycle operators contract.

CycleStockFiltration proves exact coefficient windows, their idempotence,
bounded-stock recovery and separation, and the actual one-degree window law
for multiplication by the distinguished-vertex stock. This is an exact
identity, not a claim that the one-degree estimate is always sharp after a
cutoff. Eight supporting filtration roots pass a separate full axiom audit.

Concrete proof route (subsequently closed by the follow-up)
------------------------------------------------
1. Prove Cauchy-product window continuity and the stronger right-input window
   reduction when the left factor has no degree-zero coefficient.
2. Prove scale/add/power/exponential continuity; Adams continuity requires a
   positive period. Then prove SET continuity for its explicit positive
   periods. Do not assume an unrestricted period-zero Adams law.
3. The tree cone has an X factor and thus no degree-zero part. Combine its
   one-degree gain with the heterogeneous product law to prove actual
   stockTreeStep contraction. Prove the output degree bound explicitly.
4. Apply FiniteContraction on the subtype of degree-bounded stocks, with
   horizon bound+1, and identify Picard iteration with stockIterate.
5. Prove marked-step uniqueness, then composition continuity for the actual
   outer stock's positive cycle words and block-step uniqueness.
6. Include the product bookkeeping law (or prove the precise eight-field
   projection). Only after full concrete uniqueness is proved may a future
   interface use completely characterized implementation values. Arithmetic
   operations and all defining equations must remain explicit; a graph-count
   specification alone is not a substitute for an algorithm.

The original pilot introduces NO characterized or unconstrained data holes.
Its receipts alone do not certify full bounded cycle-system uniqueness;
the follow-up supplies those proofs and separate current evidence. A fitting
one-entry or at-most-three-entry layout still does not follow.

Evidence and reproduction
----------------------------
  python validate_cycle_stock_experiment.py
  python -m unittest test_cycle_stock_builder test_cycle_stock_evidence

The validator binds current source hashes, all native/semantic audit roots,
the complete field list, precise sizes and actual standalone data audits.
It explicitly preserves the failed default-heartbeat inspector diagnostic
as success=false; only its unchanged, hash-matching two source-prefix passes
are reused. The succeeding inspector run uses the same heartbeat setting as
the existing large audit inspectors. Its wall, memory and task caps remain.

Jobs ran serially on .78 with MemoryMax=7500M, no swap and TasksMax=64.
Only current verification reports were retrieved, not checkpoints, proof
exports or caches. No push, public CI, submission or release-root migration
was performed. The paper and repository remain one project.
