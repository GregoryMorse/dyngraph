# LexBFS whole-space review through round 126

This review tracks the remaining D4 obligations for
`LEX:complexity:certificate_space` and the same initialized execution in
`LEX:thm:correct`, `LEX:thm:complexity`, `LEX:extra:setup` and
`LEX:extra:registration`. The [frozen final statement](WHOLE_SPACE_TARGETS.json)
and [whole-call exit](CERTIFICATE_SPACE_FINAL_EXIT.md) still govern acceptance.

| Checked input | Evidence and consequence |
| --- | --- |
| Ordinary BFS | The ordinary replay preflight matches all 503 frozen Lean sources and the generated audit root for 1,243 declarations. The separate ordinary CI path is available for a clean replay. [Ordinary claim map](../ordinary/PAPER_CLAIMS.md) |
| Rounds 123–124 | The actual active update returns the certificate, graph rows, links, ranks, levels and boundaries together under the shared entry invariant. [Round 124](evidence/wholespace_124/scoped_audit.json) |
| Round 125 | The audit reached its wall-time limit before delivering a kernel receipt. [Timeout evidence](evidence/wholespace_125/timeout.json) |
| Round 126 | Fresh imported-kernel replay covers 12 declarations in 11 root modules, including the complete initializer and the inert edit with its represented guard input. Of the 247 rebuilt modules, 236 compiled. The three first errors were in the final numeric comparison of the pivot read, the Boolean equation in the registration partition, and contradiction syntax in the full-bank counting bridge. The eight import failures depend on those three errors. [Round 126](evidence/wholespace_126/scoped_audit.json) |

The current certificate invariant counts a filtered list of known resident keys
and proves absence of the two scratch families at a call boundary. Derive
coverage of all occupied keys from the actual header, seed and subsequent
writes before converting that count to the entire dictionary length. The
standard stored-list and dictionary ADT laws already cover single edits
and migration. Use their existing frame and observation theorems, with
key coverage and live lengths derived for the actual procedure.

| Submissions | Proof deliverable and exit |
| --- | --- |
| 127–128 | Fix the three first errors and recheck the dependent roots. Compose the registration probe, cached tip, partition, done map and block with the actual dispatch. Prove key coverage for the initial seed and registration, and instantiate the simultaneous node/dictionary bound for an explicit registration or the at-most-two automatic endpoints. The output must carry the same records and cursors into the next client. |
| 129–130 | Connect the initialized release-aware entry to `PaperRawHistoryModel.Schedule`. Derive the next state and its word and storage invariants from the old state, and match the selected order, reachable tree, levels, boundaries and interpreted certificate history with the existing initialized pseudocode at each cut. Reuse the existing finite-word growth and time-accounting lemmas on the matched calls. Prove active key coverage through cut, reconstruction, correction, resume and cache normalization using the same list-edit frames. |
| 131–132 | Bound simultaneous resident records, temporary records and migration over the actual initialization, registration, inert and active trace intervals. Join the bounds with the existing heap, cut/resume and release observations at the specified graph size. Check the full frozen statement with fresh source, type, allowed-axiom and imported-kernel evidence. If it remains open at 132, record the first unresolved interval and missing theorem before any further submission. |

During development the guarded verifier retains each module's diagnostics if a
later phase fails. An accepted delivery records the exact shipped source hashes
and fresh imported-kernel results. Isolated root successes or individual peak
lemmas supply supporting evidence until the whole-history theorem is checked.
