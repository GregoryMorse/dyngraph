ORDINARY CYCLE-MULTISET COMPACTION BRIDGE (2026-11-04)
==================================================

Status and scope
----------------
multisets/MultisetChallenge.lean is a supporting independent interface:
199 lines, 9,472 bytes, 16 theorem targets, and two fully constrained
representation constructors. Exact official Comparator comparison, Lean's
default kernel and pinned NanoDa all pass. Ten negative receipt controls pass.
This is NOT the combined whole-paper interface, a newly closed principal
family, a promoted release root, or exact-public-commit Palomar CI.

Mathematical content
--------------------
A cycle inventory is now the ordinary Multiset of positive integers, with
repeated lengths retained. Exact bridges to the existing implementation prove:

* both round trips (every multiplicity, not just total size);
* preservation of addition, total vertex mass and cycle cardinality;
* a two-way equivalence with integer partitions of any fixed mass;
* exact reindexing of fixed-mass and bounded-mass finite sums;
* every finite weighted coordinate sum as a sum over the actual cycles;
* the cross-edge exponent as the usual pairwise gcd sum.

This supplies a shared, standard vocabulary for the remaining principal
interfaces. It does not yet rewrite or verify those recurrences in this
vocabulary. In particular, the selection/powerset reindexing, centralizer
bridge, full stock recurrences and final combined size are still pending.
No line-count saving for the complete paper is asserted from this fragment.

Trust boundary
--------------
The Challenge imports pinned Mathlib only. Finite sums are mathematical sums,
not a claim of a new executable algorithm. Two proof-bearing constructors are
abstracted in the Challenge because elaboration creates context-dependent
support-proof names. They are not free counting or algorithm oracles:

* numericCycleFinsupp is fixed at every positive coordinate, and an explicit
  extensional uniqueness theorem is compared;
* multisetNumericProfile has both data fields fixed by one complete equation;
  its other fields are propositions.

CONSTRAINED_IMPLEMENTATIONS.json lists every required constraint. All other
computational bodies are copied literally from their proof-side source.
The Solution contains no admissions. Full transitive axiom checks of all
fourteen new bridge roots allow only propext, Quot.sound and Classical.choice.
KERNEL_REPLAY.txt retains the actual two kernel acceptance messages and the
official Comparator's final acceptance. COMPARISON.json binds the ten commands
and all implementation sources to SHA-256 hashes.

Reproduction
------------
From rfg_enum/formal, using the repository's local guarded Python runner:

python development/grouped_statement/build_cycle_multiset_fragment.py --formal .
python development/grouped_statement/validate_cycle_multiset_receipts.py --formal .
python development/grouped_statement/test_cycle_multiset_receipts.py --formal .

The compile/compare driver is verify_cycle_multiset_fragment.py. It runs one
compiler at a time on .78 under MemoryMax=7500M, MemorySwapMax=0, TasksMax=64
and bounded wall time. The dependency extension uses Lean's official import
parser, the existing source-bound serial cache, and the authenticated Mathlib
pin; no external cache or unpinned proof library is introduced. Only current
reports and diagnostics were retrieved, not exports or build caches.

Remaining step 2
----------------
The original mathematical ledger remains 74/74 closed. The independent
whole-paper packaging is still open: equivariant population/transfer meanings,
source elections, all-valid support/cycle-index production, inverse forests
and determinants, refined algorithms, and their combination with the existing
labeled/structural/weighted packages under one 1,000-line Challenge. No claim
was omitted, weakened, silently promoted, pushed or submitted by this repair.
