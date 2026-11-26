# Exact-artifact verification in two bounded jobs

Attempt 645 rebuilt all 393 current source modules and checked all 3,462
literal types and allowed-axiom lists. It stopped before starting the full
kernel check because fewer than the required 1,500 seconds remained in its
one-hour session. It received no new accepted proof credit.

The recorded compilation profiles predict only 112 seconds saved by four
compiler workers. The import dependencies remain largely serial. Instead,
646 retains the completed fresh build and runs the full final check in a
separate bounded session. This changes the verification protocol, not the
formal definitions, hypotheses, operation model, or theorem statements.

The acceptance conditions are:

1. Preserve the original 645 source archive, driver, terminal failure,
   profiles, metadata logs, source files, and compiled artifacts.
2. Bind all 393 fresh binaries, all 777 source files, and the 384 previously
   accepted cached dependency binaries by their exact SHA-256 hashes. Copy
   them into a new isolated directory; check the hashes before and after.
3. Reconstruct every current theorem name, repeat all 3,462 type and axiom
   checks, and compare the results with the source-build stage.
4. Rebuild the root importing all 393 current modules and run one full
   `leanchecker --fresh --verbose AuditRoot`, including imported modules.
   No kernel splitting or accepted component substitutes for this check.
5. Retrieve the terminal evidence and independently reconcile the original
   and final archives, source bytes, binary bytes, raw logs, and exact
   theorem types. Test that altered copies of critical evidence are rejected.

Both jobs retain the 8 GB aggregate cgroup cap, no swap, and one-hour hard
wall limit. The kernel stage retains the 1,800-second maximum and
1,500-second minimum starting reserve. Lean is pinned to
`leanprover/lean4:v4.35.0-rc3`, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`.

The result must explicitly say `fresh_new_source_build: false` for 646 and
record source stage 645, kernel stage 646, separate durations, and the
combined verification duration. It must never describe 646 as rebuilding
the sources. The source-stage time-limit failure remains in the record.

Acceptance adds only the 79 frontend statements to this component chain.
It does not close physical Step/history refinement, construction or lifetime
charges, total simultaneous RAM, graph-level expected time, ordinary BFS,
either whole-paper claim, or the final full-source/GitHub CI/public artifact
and submission gates. Source and kernel evidence from separate jobs does
not eliminate the required final reproducible audit at the final commit.
