# NanoDa upstream PR draft (not posted)

**Proposed title:** Avoid recursive reduction of `Nat.succ` arguments with free variables

**Base:** `ammkrn/nanoda_lib` master commit
`0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`. The exact
[one-line patch](nanoda-upstream-succ-guard.patch) has SHA-256
`f656ecc4a466d432b8e9a006a08ed8a4afb81c30e37ea8d3a6d66af3a6dd3606`.
It is the patch already built and tested in the
[current-master guard trial](nanoda-succ-guard-195.json), recovered from
that trial's hash-verified evidence archive. No upstream PR or comment
has been sent.

A [Rust-formatted variant](nanoda-upstream-succ-guard-formatted.patch)
changes only that guard's layout and terminating semicolon. It has SHA-256
`3b3300a3d048ea203de6cc4170d1c5e49dd11f49b9f2ef5bcfc564d7ac030839`.
On the same master, both variants passed `cargo test --locked --jobs 2`
(54 unit tests, zero failures; eight documentation tests ignored). The
formatted variant also passed `git diff --check`. Repository-wide
`cargo fmt --check` fails on unmodified master and on the formatted variant:
both report 342 existing diff chunks, and their logs are identical after
normalizing checkout paths and line numbers. The
[source-bound test receipt](nanoda-upstream-guard-tests-203.json) retains
both logs and resource measurements. The formatted variant also accepted
the exact frozen full export in a separate bounded run; the
[full-export receipt](nanoda-formatted-guard-full-export-204.json) pins its
source, binary, input, output and resource hashes.

## Proposed PR description

Follow-up to [issue #61](https://github.com/ammkrn/nanoda_lib/issues/61)
and merged [PR #58](https://github.com/ammkrn/nanoda_lib/pull/58).
`try_reduce_nat` currently calls `whnf` on a `Nat.succ` argument even
when that argument contains free variables. On some exports this can
recurse deeply and overflow the default checker stack. Returning `None`
for that one case leaves it to the ordinary reduction path; other native
Nat operations retain PR #58's broader fast path.

On master `0da9f98`, the unmodified NanoDa binary overflowed a worker
stack (exit 134) on the exact 229,102,319-byte Lean 4.35.0-rc3 LexBFS
Comparator export with two checker threads. The same master plus this
one-line guard checked all 15,617 declarations in 18.85 seconds with zero
typechecker errors at the default stack. Its 8 GB, no-swap scope peaked
at 1,386,086,400 bytes with no OOM event. The separate `Unable to print
axioms` notice occurred after typechecking and is tracked by upstream
[PR #40](https://github.com/ammkrn/nanoda_lib/pull/40).
The Rust-formatted patch independently checked the same export and
configuration: 15,617 declarations, zero typechecker errors, 18 seconds
rounded wall time, 1,381,208,064-byte peak, and no OOM event. Its check
log matches the one-line trial byte for byte.

An rc3-source backport of PR #58 plus this guard also accepted the unchanged
full export at the default stack. That backport passed `cargo test --locked`
(38 Rust tests passed), accepted the upstream valid empty fixture and
rejected its invalid `ProjFromProp` fixture. The
[backport receipt](nanoda-rc3-guard-validation-200.json) records the
binary, input, patch, control and resource hashes.

The large export is retained locally pending publication of the corrected
proof repository. Before posting, replace this sentence with a public,
immutable reproducer link or identify issue #61's already public
configurations as the regression inputs. Do not claim that this local
trial is a Palomar protected pass or an upstream soundness proof.

## Release boundary

This is a reviewable local patch and draft. The author has not authorized
posting it to NanoDa, pushing the proof repositories or dispatching CI
after the earlier no-push/no-CI instruction. The public artifact link and
protected Palomar verdict remain unavailable. If authorization arrives,
recheck the upstream base and patch applicability, add the immutable
reproducer link, then submit for maintainer review.
