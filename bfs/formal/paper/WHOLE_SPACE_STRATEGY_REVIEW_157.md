# LexBFS whole-history proof after round 157

The [frozen target](WHOLE_SPACE_TARGETS.json) retains the exact initialized
correctness and expected-time statements and the coefficient `1048576`.

| Round | Fresh imported-kernel declarations | Result |
| --- | ---: | --- |
| [155](evidence/wholespace_155/scoped_audit.json) | 155 | Bank space for active edits, expected linear verification and recovery, and projection. |
| [156](evidence/wholespace_156/scoped_audit.json) | 156 | Bank space for dispatch, including the guard probe and both inert and active branches. |
| [157](evidence/wholespace_157/scoped_audit.json) | 192 | Bank space after endpoint registration, and a simultaneous bank bound and entry alignment on the actual stores throughout the checked schedule. Static results include levels, cells and intervals, transposability, separation, certificate size, event charge, fringe reconstruction, the sparse instability family, and in-place writes. |

Round 157 checked 398 module outputs, with 375 reused from the source-keyed
compile cache. Its nine new dependency modules use public Lean module headers
and preserve the legacy proof bodies byte for byte. The
[migration map](evidence/wholespace_157/concept_migration.json) records both sets
of hashes. The round timed out during elaboration of
`PaperWholeSpaceHistoryCalls.initialize_space`.

| Claim | Remaining exit |
| --- | --- |
| `LEX:thm:correct`, `LEX:thm:complexity`, `LEX:complexity:certificate_space` | Instantiate `SpaceTree` with the checked initializer and aligned history. Combine bank, heap and scratch bounds for initialization and check `PaperWholeSpaceMean.initialized_correct_mean` at the frozen type. |
| `LEX:thm:replay`, `LEX:extra:distance_witnesses` | Check the direct four-point converse for an arbitrary finite universe with residue, and type-check the two asserted exact-distance orders for every `n ≥ 5`. |
| Both papers, S08 | Reconcile exact manuscript claims and check the full fresh source closure, type and axiom outputs, imported-kernel replay and reproducible CI inputs. |
| Palomar submission artifacts | Produce and validate independent theorem wrappers, metadata, licence and source-only exports under the [Palomar gates](../../PALOMAR_PACKAGING.md). |

Round 158 separates the initializer's numeric peak calculation from the
history join and aligns the mean-cost expression with the checked timing
theorem. Its submission includes the two static joins. The next review must
record the outcome of both branches before making a whole-paper claim.
