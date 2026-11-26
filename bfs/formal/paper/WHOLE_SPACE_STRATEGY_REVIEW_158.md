# LexBFS whole-history theorem checked in round 158

Lean 4.35.0-rc3 accepted
`DynamicLexBFS.PaperWholeSpaceMean.initialized_correct_mean` with the exact
[frozen header](WHOLE_SPACE_TARGETS.json). It combines correctness and
expected work with the coefficient `1048576` for simultaneous space on the
same initialized schedule. `SpaceTree` specifies the actual release-aware
initializer and update stores, alignment to the reference schedule at every
boundary, and bank, heap and scratch observations.

The [round 158 receipt](evidence/wholespace_158/scoped_audit.json) contains
the exact checked type and the fresh imported-kernel result. It checked
195 named declarations from 401 successful module outputs, of which 398
were reused in the source-keyed compilation cache. The whole-history
theorem uses `propext`, `Classical.choice` and `Quot.sound`.

`PaperReplayCharacterization.rooted_replay_iff_four_point` also passed.
Its converse proves replay in the whole registered universe, including
unreachable vertices. It uses explicit root-firstness, uniqueness, graph
closure and exact reachable coverage. The exact-distance witness module
had separate elaboration errors, so the round's overall exit status is 1.
The previously checked family-wide lower bound and the two in-place write
bounds are recorded in [round 157](WHOLE_SPACE_STRATEGY_REVIEW_157.md).

| Input | SHA-256 |
| --- | --- |
| `WHOLE_SPACE_TARGETS.json` | `94d90c5a51cfb63594cf5da33464ececfa6df0c883119609d26361ef871863d3` |
| `evidence/wholespace_158/scoped_audit.json` | `0404ecbb53215d53d477a1e9b0ad0ee92db0acba58661faf2f46ebcc0024a48b` |
| `PaperWholeSpaceMean.lean` | `d6ba40e7412c10768a303f0d6beb0df0a62cbd998d96513fbb7276f253ad8497` |
| `PaperWholeSpaceInitializeSpace.lean` | `d576a5bbc20f73343e6a8f0ae588ddac54748be8b2cff2e8f7574b16e5068d7e` |
| `PaperReplayCharacterization.lean` | `1d688bb3a17aea5398e98b18f6878907acf4f6da171c7ea4068b78401480f749` |

| Round | Claim and acceptance |
| --- | --- |
| 159 | Check the two stated witnesses for every `n ≥ 5`. Confirm validity and exact distances `n-2` and `n-3` from the path order. Close the remaining local semantic joins explicitly against their manuscript claims. |
| 160 | Reconcile the full paper claim ledgers, including definitions, corrected component accounting and the unproved conjecture. Start fresh Lean from the exact source closure and compare the printed types and allowed axioms. |
| 161 | Reproduce the fresh source audit in CI inputs, verify independent Palomar theorem statements and their comparisons, and assemble and inspect the reviewable source-only bundles. |
