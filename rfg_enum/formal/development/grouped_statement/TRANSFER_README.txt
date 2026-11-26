INDEPENDENT DECORATED-REGION TRANSFER INTERFACE (2026-11-04)
=========================================================

Scope and verification
----------------------
transfer/TransferChallenge.lean is a development fragment, not the release
Challenge and not the complete paper interface. It has 977 physical lines,
51,482 bytes and 52 compared theorem declarations. Its imports are restricted
to the two displayed pinned Mathlib modules. The complete original 74/74
proof ledger and all earlier verified fragments are unchanged.

This extends the region/endpoint fragment by five mathematical assertions:

1. The anchored position function is determined by its unlabeled partition.
2. For t+1 cycles with lengths (ell+1)*(gamma_i+1), the number of complete
   equivariant decorated-region configurations is (ell+1)^t times the number
   of actual invariant pointed regions on the return permutation.
3. If that return permutation has no fixed vertex, the configuration count
   is zero: a region's actual header would have to be fixed.
4. When a fixed return vertex exists, its rooted graph count is multiplied
   by the number of unit cycles and the same phase factor.
5. Exact positive return periods lift by ell+1 to exact ambient periods.

The objects being counted carry every region's full graph and header. They
are not phase codes with an unproved decoration factor. The return map is
literal forward iteration on the actual zero fiber. Empty fixed-header
cases and the period-one case are included. Public ell encodes period ell+1
and gamma_i encodes return-cycle length gamma_i+1; no zero-length cycle is
implicitly permitted.

All 52 targets pass the unchanged pinned official core Comparator, default
Lean kernel and bundled NanoDa under Lean 4.35.0-rc3. COMPARISON.json binds
the exact source hashes, verifier source, protected kernel configuration,
kernel binary hash and five command results. This is not the full public-
commit Palomar workflow. No push or external workflow was performed.

Data and exactness
------------------
Nineteen proof-bearing finite constructors are definition targets, fixed by
twenty explicit field equations. Twelve are inherited from the verified
profile/region fragment. Seven new constructors fix residue zero/one,
ambient and return successors, cycle origin, fiber step and fiber return.
All their computational coordinates are specified; remaining fields are
only proof-irrelevant bounds/membership witnesses. No count or algorithm
is selected by an unconstrained definition hole.

The independent data audit rejects computational holes and graph-count or
choice oracles in the evaluator data closure. The actual count definitions
use Nat.card as specifications, not as evaluator instructions.

Source extraction preserves the original universe binder on the cycle
carrier. Implicit nonzero-instance proof sharing is avoided in dependent
fiber types by literal, fully constrained residue constructors. No checker
change, extra axiom or missing comparison was used to repair exactness.

Reproduction from the formal project
-----------------------------------
python development/grouped_statement/build_transfer_fragment.py --formal .
python development/grouped_statement/validate_transfer_receipts.py --formal .
python development/grouped_statement/test_transfer_receipts.py --formal .

The first command reconstructs byte-identical statement/configuration and
checks their hard size caps. Source-bound proof checks were serial on .78,
with MemoryMax=7500M, MemorySwapMax=0, TasksMax=64 and bounded job runtimes.
Remote scripts document their pinned paths; no proof exports or build
caches are required or copied into this repository. Tests reject twelve
stale/failing/oracle/kernel/overclaiming mutations, including removal of
NanoDa from the protected configuration. KERNEL_REPLAY.txt contains the
actual passing Comparator diagnostic retrieved with the author's explicit
2026-11-04 permission; missing kernel acceptance evidence is also rejected.

What this does not close
-----------------------
The new standalone transfer formulas do not finish every intermediate
population/owner interpretation in the region derivation. The equivariant
two-colour election assembly, full all-valid cycle-index/finite-state
producer, inverse-forest/determinant and unlabeled some-election system,
refined marked/focus/tower/layered algorithms and optimized inverse-mass
evaluation still need compact mathematical exposure. The eleven-state
compression must remain conditional where the paper makes it conditional.

Most importantly, this fragment and the uniform labeled fragment cannot
simply be concatenated: that would exceed the single Challenge cap before
adding the remaining groups. A combined, readable all-principal interface
and exact verification are still required. Step 2 remains OPEN.
