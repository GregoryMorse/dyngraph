# LexBFS whole-space review after round 155

The [round 154 review](WHOLE_SPACE_STRATEGY_REVIEW_154.md) records the earlier
initializer, correction, replay and tree-tail bounds.

Round 155 checked 374 module outputs, including 356 hits in the source-keyed
compile cache, and freshly checked 155 declarations in the imported kernel.

| Claim | Checked declaration |
| --- | --- |
| `LEX:complexity:certificate_space` | `PaperWholeSpaceActiveCall.active_bank_peak` bounds dictionary space through the actual gather, edit, positioned replay and tail. |
| `LEX:prop:verify` | `PaperVerifierPaperClaim.candidate_check_and_recover` proves acceptance and recovery for the supplied order with expected linear work. |
| `LEX:prop:proj`, `LEX:lem:undirected` | `PaperProjection.projection_correct_words`, `component_concatenation` and `arbitrary_component_order` cover projection and concatenation across undirected components. |
| `LEX:extra:component_updates` | `PaperComponentPath.no_uniform_rebuild_bound` rules out a uniform suffix-sized bound for whole-component rebuilds. `StarEnumeration.enumeration_correct_cost` checks the pseudocode for the star family. |

The [receipt](evidence/wholespace_155/scoped_audit.json) also records two
elaboration errors in dispatch. The active prelude needs the old graph-size
inequality stated using the same edited-size expression as the bound. The idle
prelude needs propositional simplification of the branch test after replacing
the Boolean result. The whole-history theorem remains open.

| Frozen input | SHA-256 |
| --- | --- |
| `WHOLE_SPACE_TARGETS.json` | `94d90c5a51cfb63594cf5da33464ececfa6df0c883119609d26361ef871863d3` |
| `evidence/wholespace_155/scoped_audit.json` | `7ff19435bdd86be8c7d2bde387f2059850ff15beed209cfee06220e78c6947fb` |
| `PaperWholeSpaceActiveBankJoin.lean` | `605972c6b830426e5e7aa7b6a4082e51ae1d8d3d3f57907a506ac210e4cf00c4` |
| `PaperVerifierPaperClaim.lean` | `eb26f6b2ed46748f0bda7dd33644fc6a3984a253061a88d9eac855b0111621c2` |

| Round | Remaining claim and exit check |
| --- | --- |
| 156 | `LEX:complexity:certificate_space`, `LEX:thm:correct`, `LEX:thm:complexity`. Check the dispatch and registration joins, the aligned schedule induction and the exact frozen initializer theorem. |
| 157 | Both papers. Reconcile claim statements and quantifiers with their Lean types, run a fresh source audit, and freeze the reproducible CI inputs. |
| 158 | Both papers. Check the independent theorem comparisons, metadata, licence and source-only artifacts against the [Palomar gates](../../PALOMAR_PACKAGING.md). |
