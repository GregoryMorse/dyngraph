THE FLAT TWO-HEADER MASTER FORMULA
=================================

Verified mathematical scope
---------------------------
flat_master/FlatMasterChallenge.lean is 266 physical lines / 8559 bytes.
All three proposition targets pass the unchanged official Comparator,
Lean 4.35.0-rc3 default kernel and pinned NanoDa. The actual data-hole audit
checks 59 definitions and finds no computational proof hole. Exact-source
binding and all 15 corrupted-receipt controls pass. Only propext,
Classical.choice and Quot.sound occur. This is a scalar FL1 mathematical
interface, not a complete registry entry, full-key level evaluator or CI run.

The master is a closed finite formula
-------------------------------------
The source/sink DAG table is an explicit decreasing recurrence. From it:

* flatMasterCore is the flat-strong count, not a supplied terminal table.
* flatMasterCone sums prescribed-source DAGs with sink-cover choices.
* flatMasterLimbo enforces incoming coverage from the permitted pool and
  outgoing coverage toward the next focus, with all other bits free.
* flatMasterShell subtracts the empty portal subset precisely for empty
  limbo, not uniformly at every shell.
* flatMasterProduct uses terminal size plus deeper LIMBO sizes for each
  permitted pool; deeper cone sizes do not enter that pool.
* flatMasterMultinomial allocates all physical labels. Header and first
  portal are prescribed, while later portals are singleton label groups.
* flatMasterTails consumes a portal and its cone/limbo populations at
  each step. Its full nonempty-profile list has no omissions or duplicates.

FlatMasterSpecification gives the exact profile grammar, no-duplicate
property, factorial identity for every label multinomial, cone/limbo graph
interpretations and the whole master count on every finite labeled carrier
with a prescribed distinct second header. Orders zero and one give zero.
The graph population is the original loopless strong graph, acyclic after
deleting the entry, and T1/T2-reducible at the second header.

The native FL1 formula, recursive shell product and original graph census
are connected by proved equalities in FlatMasterPackages. The statements
do not import these native algorithms or replace a count by an arbitrary
function. The independent Challenge includes the complete finite formulas.

Evidence and reproduction
---------------------------
Source modules: FlatMasterModels, FlatMasterPackages,
FlatMasterSolutionRoot, InspectFlatMaster. InspectFlatMaster uses the
existing StatementDependencyAudit. build_mathematical_interface.py retains
literal computational bodies and replaces proposition proofs only.

flat_master/ contains current BUILD_REPORT, STATEMENT_DEPENDENCIES,
COMPILATION, AUDIT_COMPILATION, COMPARISON, DATA_AUDIT, KERNEL_REPLAY,
VERIFICATION_PLAN, VALIDATION and NEGATIVE_CONTROLS receipts. Check locally:

  python rfg_enum/formal/development/grouped_statement/validate_compiled_interface.py \
    --formal rfg_enum/formal \
    --profile rfg_enum/formal/development/grouped_statement/flat_master
  python rfg_enum/formal/development/grouped_statement/test_independent_receipts.py \
    --formal rfg_enum/formal \
    --profile rfg_enum/formal/development/grouped_statement/flat_master

Verification ran serially on .78 under MemoryMax=7500M, swap=0 and tasks=64.
Compilation/inspector peak was 571371520 bytes; exact comparison peaked at
1181761536 bytes. No local Lean compiler, full proof-library rebuild,
checkpoint pull, build-cache download or external CI dispatch was used.

Scope boundary
---------------
This exposes the scalar master part of cert:fmm. The full degree/return
key tables, original graph/shell coordinate refinements, recursive tower
histograms and memoized layered algorithm are separate obligations in the
all-principal interface. The original proofs remain preserved. Do not mark
the full cert:fmm algorithm, all 74-row independent coverage, a fourth
registry entry, whole-paper release or clean public build as closed here.
