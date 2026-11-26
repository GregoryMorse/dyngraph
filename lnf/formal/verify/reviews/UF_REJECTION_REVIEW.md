# UF rejection rollback: confirmed finite source failure

The same five-vertex replay on local Python 3.14 and bounded-server Python 3.9 returns False and restores graph values, but changes DFS parent[2] from 4 to 1, ordered Tree children, intervals and reverse timestamps. The old and new observations match across interpreters. Source hashes are unchanged. This is a source replay, not yet a kernel-verified counterexample or a universal proof.

Create UFHybridLNF(root=1, rebuild_factor=1000000), register 4,2,3,5, and accept (1,4),(4,2),(2,3),(1,5),(5,2),(1,2). Snapshot the state, then insert (3,5) with irreducible_is_error=False. It rejects via fallback. That branch withdraws the edge and rebuilds instead of restoring the saved DFS. Rebuilding a consistent tree is insufficient for the declared pre-call tree/timestamp equality.

This is the UF caller's rejection/rollback promise and a snapshot-binding scope blocker; it does not itself refute D3's guarded DFS clauses. The original paper/algorithm/checkers were not edited. The current ledger remains honestly partial. Preserve both editions/previous proofs and classify the exact caller/paper scope before changing it.

Evidence: UF_REJECTION_REPLAY.json and evidence/uf_rejection_replay.py. The server needed an empty import-only cfg placeholder because its isolated source pack omits the optional standalone-example module. No cfg API was called; placeholder and replay logs were fetched into .lake.

Next: retain this original-source witness, prove an exact kernel witness from the actual control/data behavior, and prepare a minimal general rollback correction with CORRECTIONS.json and versioned source bindings. Do not assume a rebuild equals the old jungle, patch frozen old proofs/checkers to hide the mismatch, or promote finite tests to universal correctness. Re-review all affected claims and preserve the full original audit/resource controls. The broader D3/caller domain/termination/cost and known repair counterexamples remain open.
