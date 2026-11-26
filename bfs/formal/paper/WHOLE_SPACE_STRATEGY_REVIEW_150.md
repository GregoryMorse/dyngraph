# LexBFS whole-space review after round 150

The [frozen theorem and measure](WHOLE_SPACE_TARGETS.json) still have the
same initialized correctness and expected-time conclusions, the same
history, and the coefficient `1048576` for simultaneous space. The final
proof must derive the capacity and occupancy it uses from the finite input
and the maintained model. The base of the analysis is the RAM pseudocode
and its costed dictionary and list operations.

| Round | Fresh-kernel declarations | Closed in scope |
| --- | ---: | --- |
| [147](evidence/wholespace_147/scoped_audit.json) | 115 | Combined correction-bank peak and the head's position reads. |
| [148](evidence/wholespace_148/scoped_audit.json) | 120 | Aligned active/inert dispatch, inert dictionary peak, and the initializer's index peak on supplied search output. |
| [149](evidence/wholespace_149/scoped_audit.json) | 126 | Registration and dispatch composition, actual initializer index input occupancy, publication frame, position maintenance, and cleanup's done-bank reads. |
| [150](evidence/wholespace_150/scoped_audit.json) | 136 | Matching the actual action history to the reference schedule, correctness and expected charge of the action fold, initializer dictionary peak, suffix position reads, tail dictionary peak, registration size normalization, and exact bank observations for the action history. |

Round 150 checked 302 module outputs, with 293 reused from the source-keyed
compile cache. The fresh imported kernel accepted the roots listed in its
receipt. The full round still has failed modules. The initialized time
aggregation needs the action-count inequality from the checked trace.
The composed active observation also needs arithmetic on uniform aliases
for correction capacity, cache return and cleanup, and the retained
registration position bank. See the exact diagnostics in the verification
ledger and raw receipt.

| Verified source or receipt | SHA-256 |
| --- | --- |
| `WHOLE_SPACE_TARGETS.json` | `94d90c5a51cfb63594cf5da33464ececfa6df0c883119609d26361ef871863d3` |
| `evidence/wholespace_150/scoped_audit.json` | `a39934d297ed225d330f90f8c51d9c8a63ca275b92cf4644c6672cc6e0677d12` |
| `PaperWholeSpaceActiveBankPoints.lean` | `a97cb7a5a52dc60ab26676e394f010904f72442d67d4b39af2ceb0175ae04996` |
| `PaperWholeSpaceInitializerBankPoints.lean` | `44d55f00bded1e4651d2a37a39e89da154363d62ab1825b620e7328fdf78c2cb` |
| `PaperWholeSpaceHistorySchedule.lean` | `d9c0d32495e9b38ed4966cb6411df4b8be45849661ce558f0a5ea4931ac5193b` |

| Round | Paper claims and exit evidence |
| --- | --- |
| 151 | `LEX:thm:correct`, `LEX:thm:complexity`, `LEX:extra:mixed_sequences`, `LEX:complexity:certificate_space`. Check initialized time aggregation. Check the actual positioned replay, active gather/head, guard, registration, and tail composition through `BankTree` and the bound that joins it with heap and scratch. Run independent roots in the same batch so an upstream elaboration error cannot mask unrelated progress. |
| 152 | `LEX:complexity:certificate_space`, `LEX:extra:reclamation`, `LEX:thm:complexity`. Connect the initialized bank, native heap and scratch observations to the same schedule and active release points. Derive `SpaceTree` and the exact initialized theorem from that witness. Retain the previous time, correctness and projection conclusions and compare the checked type with the frozen target. |
| 153 | Both papers. Reconcile the claim ledger and corrected manuscripts with the exact checked statements. Check the final proof closures from fresh source and validate the replay and GitHub CI inputs. |
| 154 | Both papers. Verify the reviewable Palomar bundles, the publication-tree privacy check and the physical Lean line limit. Retain the final receipts and verify the exported inventories. |

At the next review, verify the full theorem type and the release coverage.
The binding joins use current bank lengths and their checked representations.
Pass state projections explicitly at module boundaries so the elaborator
does not expand the full computational model to identify the same store.
