# Pinned checker CLI source review

Read-only inspection of the installed Lean4.35.0-rc3 `src/lean/LeanChecker.lean`
found no help mode. No executable was invoked for this inspection. The source
SHA-256 is4a406b8ed95da0377206600b7b00a03bedc05102c0fadad641ffe0bfdb95122f.
The source
partitions all dash-prefixed arguments into flags, then recognizes only the
documented export/silent/verbose/fresh modes. An unrecognized `--help` is removed
from positional arguments and otherwise ignored. With no positional arguments,
the ordinary olean path obtains the current module from the working-directory
Lake manifest; without one, it returns the anonymous module name. Non-fresh
checking searches matching module prefixes and creates replay tasks for matches.

This provides a source-based explanation for why a supposed help query can run
real, parallel proof checking and allocate substantial memory. The incident did
not capture its target-module/task list or working-directory resolution, so
the exact allocation path and effects on unrelated work remain unestablished.
Do not turn this inference into a measured runtime trace or a proof result.

The current583 audit requests `--fresh` on its explicit combined root inside
the verified8GB/no-swap cgroup. Its receipt and deadline requirements are
unchanged. The installed checker describes itself as using Lean's kernel to
detect environment manipulation; it is not an independently implemented
external proof checker. A fresh replay and an independent implementation are
different claims. No historical receipt is relabeled.

Every Lean-related invocation, including presumed help/version modes, must use
the required resource guard. Discover flags by source/docs, not unguarded probes.
See LEAN_UTILITY_GUARD_RULE.md and the preserved resource-incident JSON.
