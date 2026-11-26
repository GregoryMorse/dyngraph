Equivariant cycle-profile recurrence core -- verified partial interface
=====================================================================

Status
------
profiles/ProfileChallenge.lean is 595 physical lines / 32,782 bytes. It is
independently compiled from its Solution and imports only canonical Mathlib
and core. Exact pinned Comparator, Lean's default kernel and bundled NanoDa
all PASS. Its data-hole and evaluator-oracle audits PASS. Twenty-five
theorems and twelve fully constrained representation definitions are compared.
This is one verified equivariant core, not twenty-five newly closed paper
obligations, and NOT the completed whole-paper Challenge.

All original 74/74 proof obligations, earlier passing candidates and frozen
receipts are unchanged. The 995-line uniform-labeled candidate has not been
overwritten or promoted. No Python sequence, OEIS value or manuscript claim
has changed. No push, CI dispatch, submission or registration was performed.

Mathematical meaning
--------------------
The statement shows the complete finite arithmetic bodies for B,D,A and
the two signed marked tables, coupled to the fixed-header table. These
marked tables are NOT by themselves the some/every source-election system.
Profiles have finite cycle multiplicities, with no zero-length cycles.
Integer partitions, bounded selections, binomial multiplicities, gcd edge
kernels, source inclusion-exclusion, proper-remainder guards and the
single-block-orbit phase factor are all explicit. No count callback is
left unspecified in the evaluator.

CycleAddress identifies the six tables. cycleRank uses vertex mass first
and stages 0 through 5 second. cycleTransition evaluates their displayed
finite arithmetic formulas; cycleRun starts every entry at zero and performs
a finite number of updates. compiledCycleTable queries each address after
its rank-plus-one number of rounds.

The three principal statements in this fragment assert:

* The computed table satisfies every displayed simultaneous recurrence.
* Every all-order solution of those recurrences is that computed table.
* Its fixed-header output is the ordinary cardinality of the actual
  invariant loopless strongly connected graphs with a valid fresh root.

The carrier and one-step cycle permutation are defined explicitly. A
profile of mass N describes N private vertices plus one distinguished
fixed root: its header output concerns N+1 vertices, not N vertices.

ProfileEngineCorrectness.lean proves strict decrease of every effective
lookup, stabilization and uniqueness. ProfilePackages.lean supplies the explicit
cardinality bridge to the original proven region counts.

This is a reference evaluator and a statement-normalization result, not
a new faster enumeration algorithm. The round bound is a dependency-depth
bound, NOT a polynomial wall-clock or operation-count claim. The separate
uniform labeled interface retains its own explicit arithmetic/bit bounds.

Exactness and representation controls
-------------------------------------
Mathlib otherwise selects different zero/one/power dictionaries for some
legacy core arithmetic. A local, explicitly delimited instance scope
preserves the original kernel terms. The checker is unchanged.

Proof-bearing profile, bounded-vector and listing constructors are compared
through thirteen exhaustive equations fixing every computational field:
bound and multiplicity for a profile; every coordinate's Nat value for an
anchor vector; the entire elements list for a finite listing. Their remaining
fields are propositions and hence proof-irrelevant. The twelve constructors,
their literal bodies and all these equations are listed in
profiles/CONSTRAINED_IMPLEMENTATIONS.json. No counter or arbitrary program
is exempted or supplied as a free oracle.

AuditProfile.lean checks every computational definition for holes and follows
the actual evaluator's data closure. That closure contains no graph-count
function, Nat.card or Classical.choice; graph populations occur only in the
correctness specification/proof, not the computation. The audit and exact
source hashes are retained. No proof exports or build caches were retrieved.

Reproduction and evidence
-------------------------
From this directory, use the repository's guarded local Python runner:

  python build_profile_fragment.py --formal ../..
  python validate_profile_receipts.py --formal ../..
  python test_profile_receipts.py --formal ../..

The builder binds its own source, the exact dependency report and original
native source bytes. It does not use lexical matches of local binder names
as global declarations. Current reports cover all five new mathematical
modules, independent statement compilation, exact comparison, both kernels
and the two data audits. Eight negative controls reject stale/failing/
overclaiming receipts. Server drivers check their hard caps and serialize
compilers. This is not a substitute for clean official public-commit CI.

Remaining step-2 scope
----------------------
The whole-paper first-entry target is still OPEN. This core does not yet
expose the full orbit-transfer interpretation, rooted/exit/Burnside sums,
equivariant source-election assembly, all-valid cycle-index/derangement
construction, inverse forests/determinants, or refined marked/focus/tower/
layered counting algorithms. It does not establish the conditional
eleven-state illustration unconditionally.

The 595-line core and the 995-line labeled/structural candidate are separate
verified fragments, not a combined eligible statement. Further shared
mathematical abstraction and combined exact verification are still required
under the 1,000-line / 100-KiB cap. No necessity or impossibility of a single
registry entry has been proved, and the authorized one-paper/one-entry scope
has not been changed.
