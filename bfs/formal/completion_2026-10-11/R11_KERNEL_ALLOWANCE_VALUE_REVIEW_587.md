# Exact-value proof method after the depth experiments

585 (default512) and586 (local4096) both stopped in under2seconds at elaborator
recursion depth; neither started a full rebuild or gained proof credit. Their
sources/logs/quota receipts were retrieved and archived before this repair.
The ineffective local recursion option is removed; default settings resume.

Read-only inspection of the pinned4.35.0-rc3
`src/lean/Lean/Elab/Tactic/Decide.lean` identifies the built-in `decide +kernel`
route: `doKernel` builds an ordinary decidability proof and adds it through
`mkAuxLemma`, causing the kernel to check it directly. The native path is a
different branch and cannot be selected simultaneously with the kernel flag.
No executable was used to discover this behavior.

587 uses `decide +kernel` ONLY for the closed equality between5172722 and the
unchanged allowance expression. It does not trust the earlier numeric probe,
add a native-evaluation axiom, install custom elaboration, or assume a cost.
The produced proof and its dependencies must still pass ordinary axiom checks
and the fresh combined kernel replay. The source policy and allowed axiom set
remain unchanged. No accepted predecessor file, runtime procedure or bound
value changes. This is a proof-method test, not an accepted result.

All physical memory/time caps remain:8GB aggregate/no swap, Lean7168MiB,
300s per module,1200s fresh replay,3600s cgroup. The six composition modules
retain the15s gate, with the new exact-value witness separately timed. Counts
remain32/3007/289 fresh/673 closure/384 cache. Full controller, graph, total RAM,
expected runtime, both papers and all final submission gates remain OPEN.

Observed587 screen:27.348s total, including24.135s for the exact-value witness
and3.213s for all six composition modules. All32 public candidate declarations
compiled, and the15s composition gate passed. The witness is kernel-checked in
that compiler run; this is still a nonaccepting screen. The full accumulated
fresh build/type/axiom/combined-kernel audit is running. No accepted proof count
or full-round status is promoted.584's equivalent six-module screen took78.573s;
these are proof-verification timings, not Python/runtime benchmark results.
