# LexBFS whole-space review after round 142

The [frozen initialized theorem](WHOLE_SPACE_TARGETS.json) governs this
review. It requires the same initialized schedule, its existing correctness
and time conclusions, and a certificate footprint of at most
`1048576 * (graphSize + 1)` at every call point. The ordinary BFS
[immutable replay inputs](../ordinary/WORK.md) still match 503 modules
and 1,243 declarations. Ordinary BFS final replay and publication checks
remain in the submission round.

## Entry evidence

Round 142 verified 273 module outputs, with 266 reused from the
source-keyed compile cache. The exact Lean 4.35.0-rc3 imported-root check
using `lean4checker --fresh` passed for 95 declarations. The new results
include the active edit's publication agreement and the reconstruction
bank peak, which combines the simultaneous resident and migrating
dictionaries using the proved bound on memo walk visits. The active
guard/dispatch adapter still fails before the history proof can elaborate.
Initializer publication and its entry wrapper compiled and were imported
through their return theorems. The next audit also names their agreement
theorems directly. [Round 142 receipt](evidence/wholespace_142/scoped_audit.json)

| Input | SHA-256 |
| --- | --- |
| Round 142 receipt | `fcd2f4fdea13b59a07c182c508960c497ebdb7b9e4cbbb725f05448776ebd298` |
| `PaperWholeSpaceHistoryPublish.lean` | `93c2f7ec9c86b92f05c1c17564f5ab10c350c6b8136c5ac199e8d05cb7fd0329` |
| `PaperWholeSpaceReconstructPeak.lean` | `44fe3b07ba4bf7d65c68457e4e13208f0897e5045e3ab9f6714f2d31ef010300` |
| `PaperWholeSpaceInitialPublish.lean` | `19a00b4b7a788fc85a4cfca01ee75c2a34aab690c8a0c72402b6650d9342e78f` |
| Frozen `PaperWholeSpaceCorrectionPoints.lean` | `de197f761834613cac43012aad2f01cbd13292d2c5fa5a0a9b10de26d1b5be25` |

## Remaining rounds and gates

| Round | Claims | Proof and acceptance gate |
| --- | --- | --- |
| 143 | `LEX:thm:correct`, `LEX:thm:complexity`, `LEX:extra:mixed_sequences`, `LEX:extra:reclamation` | Pass the whole-guard adapter with checked active publication and word margins transported through the exact pivot. Check the direct initializer agreement roots and the finite-history trace on the actual steps. Check clear, collapse, collection, drain preparation, and the selected surgery branch using the same returned banks and release points. Record any failed interface by theorem name and first error. |
| 144 | `LEX:complexity:certificate_space`, `LEX:extra:reclamation` | Join correction discovery, surgery and reseed to preparation. Bound the remaining guard, cache and initializer install/publish intervals on the actual inputs. Use the proved heap, bank migration and native scratch bounds to derive a simultaneous peak for each call branch at the edited graph size. State the certificate ownership projection and its release points in Lean. |
| 145 | `LEX:complexity:certificate_space`, `LEX:thm:complexity` | Fold those observations over the same initialized finite schedule. Check `PaperWholeSpaceHistory.SpaceTree schedule` and the exact frozen initialized correctness/time/space theorem, with no future capacity, ownership, visit or footprint premise. Verify root types, exact source closure and allowed axioms in a fresh imported-kernel run. |
| 146 | Ordinary BFS and LexBFS submission | Match both corrected manuscripts to the exact checked roots and archive the claim ledgers. Run fresh independent whole-source verification. Check the GitHub replay inputs and produce the reviewable Palomar bundles, including the independent Challenge size check. Leave publication actions subject to the existing authorization. |

Use the already checked ADT laws and measured lifetimes. A new field-level
encoding needs a named gap that the existing law cannot discharge.
Close a claim only after its acceptance gate passes. If a phase is still
open at the end of round 146, give the exact failing statement or missing
composition and the receipt before another submission.

Round 143 checked 98 declarations with the fresh imported kernel, adding
the direct initializer publication, initialized agreement and initialized
domain roots. The active dispatch compiler reached the 150-second module
limit. The clear proof failed on a natural-number transitivity lemma and
the branch discriminator rewrite, so the collection and surgery roots
were skipped. Round 144 factors the dispatch execution identity, fixes
the clear proof and checks the full correction-bank and guard
observations. The schedule and simultaneous whole-call theorem remain
open. [Round 143 receipt](evidence/wholespace_143/scoped_audit.json)

Round 144 checked 99 declarations. It added `active_execution`, which
substitutes the actual guarded pivot and native fields without unfolding
the active edit. The active dispatch theorem now elaborates far enough
to report the budget and mean-goal mismatches. Clear reaches the
three-way append of both child traversals and the parent erasure.
Round 145 supplies those exact budgets and append proofs, and checks
initializer index, cache and guard space on the existing bank model.
The [round 144 receipt](evidence/wholespace_144/scoped_audit.json) has
SHA-256 `4832118e417c40417f9512276a0c91dbcbcdf4859e4b2b715846667f307c56e5`.
The finite-history join and the full frozen `SpaceTree` still require
their own checks before submission.

Round 145 checked 107 declarations. The actual active dispatcher now
returns the same selected suffix and published state as the cached
reference and preserves the certificate key domain with the expected
charge. The guard's position-bank peak, destructive clear, collapse,
and collection all passed. `correction_volume` bounds the actual input
and later-event volume at the edited graph's size. The inert/active
composition and its per-action wrapper had a typed-binder syntax
error. Preparation hit Lean's default recursion depth, and local
rewrites remain in surgery and cache ascent. Round 146 repairs those
dependencies and checks the position-maintenance and positioned
replay intervals. Publication checks still depend on the full frozen
space root. [Round 145 receipt](evidence/wholespace_145/scoped_audit.json)
