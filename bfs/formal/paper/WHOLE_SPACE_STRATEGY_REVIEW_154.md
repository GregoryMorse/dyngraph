# LexBFS whole-space review after round 154

The [frozen initialized theorem](WHOLE_SPACE_TARGETS.json) keeps the exact
previous correctness and expected-time conclusions and the `1048576`
simultaneous-space coefficient. The remainder uses the checked mathematical
RAM observations and the same graph and enlarged-universe size at each call.

| Round | Fresh-kernel declarations | Checked result |
| --- | ---: | --- |
| [151](evidence/wholespace_151/scoped_audit.json) | 142 | Initialized correctness and expected time. Cache, cleanup return and workspace bounds. Whole-action addition of bank, heap and scratch bounds from a supplied `BankTree`. |
| [152](evidence/wholespace_152/scoped_audit.json) | 144 | Correction and resumed search use actual returned stores. Registration counts the retained position bank at the edited graph size. |
| [153](evidence/wholespace_153/scoped_audit.json) | 146 | Initializer heap and scratch bound. Definition of `SpaceTree`, including the aligned initial and returned entry model. |
| [154](evidence/wholespace_154/scoped_audit.json) | 148 | Positioned replay and tree-tail bank bounds on the actual caller's stores. Expected linear rebuild for a supplied connected component with indexed adjacency. |

Round 154 checked 356 module outputs, with 311 reused from the guarded
source-keyed compile cache. The active caller draft contained a duplicated
theorem result after its proof assignment. That parse failure prevented the
dispatcher and final initialized theorem from reaching the kernel. The
verifier branch needs seven existing component and star modules in its
dependency closure. Round 155 removes the duplicated result and resolves
missing imports from the exact committed `paper/deps` sources.

| Frozen input | SHA-256 |
| --- | --- |
| `WHOLE_SPACE_TARGETS.json` | `94d90c5a51cfb63594cf5da33464ececfa6df0c883119609d26361ef871863d3` |
| `evidence/wholespace_154/scoped_audit.json` | `0da32e7f883f9664001337a16ae098a2480d4fccf55f39d8465841c3e73c2842` |
| `PaperWholeSpacePositionedBankJoin.lean` | `27bdca3265bde723054422ce184cdb2f602b8d8f511b70a8d5897777f3b159b1` |
| `PaperComponentRebuild.lean` | `510327a31b89d7a4241eebdf62aa2cf72a06f24408c69a25b770e3807927ab88` |

| Round | Claim and exit check |
| --- | --- |
| 155 | `LEX:complexity:certificate_space` and `LEX:extra:reclamation`. Check the active gather and head against the already checked positioned replay, preserving the returned state and key models. `LEX:prop:verify`, `LEX:prop:proj`, `LEX:lem:undirected`, `LEX:extra:component_updates`. Check the independent verifier and projection roots with the full import closure. |
| 156 | `LEX:complexity:certificate_space`, `LEX:thm:correct`, `LEX:thm:complexity`. Carry the guard and registration joins through `BankTree` and entry alignment on the same initialized schedule. Check `PaperWholeSpaceMean.initialized_correct_mean` against the exact frozen type and allowed axioms. |
| 157 | Both papers. Complete the semantic claim-to-type reconciliation and fresh whole-source audit of the required roots. Check the exact source pins and reproduce the CI inputs. |
| 158 | Both papers. Verify the independent statement comparisons, licence, metadata, reproducible source-only export and reviewable bundles against the [Palomar gates](../../PALOMAR_PACKAGING.md). |

Any remaining check must identify its open theorem and the exact failing
argument or evidence. The review routes preserve all earlier receipts.
