# Initialized-history delivery and evidence cleanup

Proof delivery: `58b215c113788cc7c8a626f4b5caee9d4de31323`.
[Accepted receipt](RAW_HISTORY_ACCEPTED.json): 668 modules, 3,318 exact statements
and ten new results, with fresh allowed-axiom and imported-kernel checks.
This proves initialized actual-state history composition under explicit numeric
domains; global domains, simultaneous mathematical space and the remaining
paper obligations are open. It is not whole-paper verification.

The immutable [recovery index](../history/segments/rawhistory-10.index.json)
records 72 terminal middle-diagnostic files (attempts 02-09), totaling
13,709,642 bytes. Their complete Git bytes and 9,720 retained files were checked
before pruning; all physical Lean sources and drafts remain. The first freeze,
latest diagnostic and accepted canonical evidence remain on disk. Eight empty
directories were then removed without recursive deletion; see
[the separate directory receipt](RAW_HISTORY_EMPTY_DIRECTORY_CLEANUP.json).
Recovery uses the exact path/blob/size/SHA-256 index and the
[existing reader](../history/README.md). The
[post-cleanup recovery check](evidence/rawhistoryfinal_10/history_recovery_checks.json)
revalidated the accepted receipt and all eight retired source inputs.

On authorized server `.111`, only derived Lean objects from the ten terminal,
owned raw-history diagnostic directories were removed: 2,244,743,416 bytes.
[The server receipt](RAW_HISTORY_SERVER_CLEANUP.json) records each input hash.
All source files, inputs and logs remain there; the accepted canonical cache
and unrelated workspaces were preserved.

The [workspace check](evidence/rawhistoryfinal_10/workspace_checks.json) covers
9,714 physical Lean files and archive members. The largest file is
`evidence/rawhistoryfinal_10/PaperTypes.lean` at 3,324 physical lines; no file
exceeds 10,000. Current BFS manuscript-path findings are zero. Private manuscript
originals and revisions remain ignored in `bfs_paper/`; no manuscript copies
were added to recovery archives. Frozen verification receipts and source hashes
were preserved. Other projects, Git history, push and CI were untouched.

The ledger remains at 3/17 completed major obligations and seven whole-claim
closures. [The bounded next work cards](D4_NEXT_TARGET.md) cover global numeric
domains, maintained mathematical storage and primitive-space composition within
the paper's explicit computational model. No host-runtime verification gate was
introduced. This cleanup does not assert whole-monorepo readiness.
