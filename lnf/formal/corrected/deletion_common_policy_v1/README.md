# Deletion selector correction v1 (applied to COPIES only)

Authorized by the user 2026-10-22 ("Apply corrections, build D1/D2"). The authoritative
`lnf/lnf_red.py` and `lnf_paper/reducibleloopnestingforest.tex` are UNCHANGED (their hashes
remain bound by the source/claim checkers). This directory holds the copies with
`evidence/deletion_common_policy.patch` applied:

- lnf/lnf_red.py (sha256 c0a34c6b...7e41): the back-cross shortcut is skipped when a TREE repair moved vertices (`moved is None and ...`).
- lnf_paper/reducibleloopnestingforest.tex (sha256 527696a5...6f23): same guard in the deletion algorithm.
  Since 2026-11-09 this manuscript copy is no longer tracked; it is preserved byte-for-byte in the
  ignored private tree at `lnf_paper/private_history/lnf/formal/corrected/deletion_common_policy_v1/lnf_paper/reducibleloopnestingforest.tex`
  (see `lnf/formal/history/publication_2026-11-09/manuscript_preservation.json`).

Why: the original selector fails on 16 of the 1,024 old/current-reducible pairs in the fixed
six-vertex DFS family; the candidate fails on none (finite evidence only, evidence/deletion_common_policy.json).
Proof status: corrected abstract action has substantial kernel support (DeletionRepairCommon,
DeletionSelectionReview, DeletionExtraCommon, ...); the general corrected final-forest proof
(global enclosing-family completeness) is still open. Promoting the copies into the bound
inputs requires re-running source bindings and updating CORRECTIONS.json; not done here.
