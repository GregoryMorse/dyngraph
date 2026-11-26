# LexBFS independent-checker handoff (draft; not sent)

This is a prospective Palomar maintainer report for the corrected dynamic
LexBFS paper. The proof repository has not been pushed, the Palomar workflow
has not been dispatched, and no registry verdict has been issued.

## Exact input and observed result

- Submitted toolchain planned: `leanprover/lean4:v4.35.0-rc3` (Lean commit
  `470d5ce1400764999581fd26d5d72b00d990b0f4`). The source-only LexBFS
  proof archive has SHA-256
  `78da6529e91e070ed24f43f651a89cc6f54e17c4158b3aa02990b89d49e0bd49`.
- The frozen 229,102,319-byte Solution export has SHA-256
  `13b9dafec49a2754320c4d0bc241d442dab516afc8060b22cc68fcbfd3f2d019`.
  Comparator built the 933-job project and Lean's kernel accepted its
  source-bound export. The bundled NanoDa binary (SHA-256
  `8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8`)
  aborted with a worker stack overflow. The [standalone receipt](standalone-comparator-170.json)
  and [transcript](standalone-comparator-170.log) record that run.
- A serial replay of the same bundled checker also overflowed, with no OOM
  event. Setting `RUST_MIN_STACK=536870912` inside its sandbox did not
  change the result. The earlier isolated proof-term edits left the public
  theorem statements unchanged; they rebuilt and passed Lean's kernel but
  still overflowed in bundled NanoDa. The round-177 trial had an 8 GB cgroup
  cap, 5,782,249,472-byte peak, and zero OOM events. Its [receipt](nanoda-proof-wrapper-177.json)
  and [transcript](nanoda-proof-wrapper-177.log) are source-bound diagnostics.

## Exact induction-boundary study

Three further isolated, source-hashed trials on `.111` retained the exact
public statement of `DynamicLexBFS.PaperFirstHitPass.run_bound`. All used the
pinned Lean 4.35.0-rc3 bundle, an 8 GB no-swap process-tree cgroup, at most
two CPUs, and the same default-stack NanoDa configuration. Each full build
and Lean kernel check passed. The [combined receipt](nanoda-induction-study-182-184.json)
binds all trial source/export hashes, adjacent-prefix verdicts, memory
events, and the [wrapper](nanoda-proof-structure-182.patch),
[cons-step](nanoda-proof-structure-183.patch), and
[state-quantified](nanoda-proof-structure-184.patch) source patches. The
patches apply cleanly to the frozen source; none was promoted.

| Trial | Failing declaration in the new export | Passing boundary or qualification |
| --- | --- | --- |
| 182: move the original proof to a private theorem | private `run_bound_impl` | preceding synthetic arithmetic proof |
| 183: split out the cons step | public `run_bound` induction | private `run_bound_cons` |
| 184: quantify state outside the induction | private `run_bound_all` induction | preceding cons-step was not separately probed in 184; it passed in 183 |

Thus naming the same proof merely moves the stack failure to the private
implementation. Factoring the cons case makes that helper independently
checkable, but the full list-induction proof still exceeds this NanoDa
worker's stack. The 184 private-induction prefix failed after 116,780,759
export bytes; the preceding cons-step has the same boundary length as the
passing 183 prefix, but byte identity was not checked. All three full trials
peaked below 5.79 GB with zero OOM events,
and their isolated server folders were removed after their logs and source
hashes were recovered locally. These results isolate a checker resource
failure; they do not prove that source-level restructuring can never clear it.

Two more bounded trials tested a named state-quantified `RunBounded`
predicate (187) and induction on list length through `Nat.rec` (188). The
public `run_bound` statement remained byte-identical to the frozen source.
Both changed modules and the complete 933-job solution built under Lean
4.35.0-rc3, and Lean's kernel accepted both full exports. The bundled
NanoDa checker still overflowed. Prefix checks accepted the private
`run_bound_cons` helper and failed at the immediately following private
`run_bounded_all` induction in both exports. The first 188 clean build
stopped at the process-count guard before reaching the changed module;
resuming from those clean outputs with one Lean thread per process passed.
All completed runs used an 8 GB no-swap cgroup and recorded zero OOM events.
The [187–188 receipt](nanoda-induction-study-187-188.json) includes exact
source and export hashes, build and checker verdicts, adjacent prefix
boundaries, resource peaks, and hashes of the locally recovered raw logs.
The [named-predicate patch](nanoda-proof-structure-187.patch) and
[length-induction patch](nanoda-proof-structure-188.patch) apply to the
frozen source. Neither trial was promoted. Both isolated server folders
were removed after hash-verified retrieval.

## Compact frozen-theorem reproducer

A standalone export of just the **frozen**
`DynamicLexBFS.PaperFirstHitPass.run_bound` dependency closure is 7,662,297
bytes (SHA-256 `2d92ac578cb53c97e9cc66618026d220a9f7a6558fea2e9b2be83f66c90a25af`).
`lake check --from-export` accepted this exact export with Lean's default
kernel and reported only `propext` and `Quot.sound`. The pinned bundled
NanoDa binary, with its default worker stack and a 256 MiB process stack,
exited 134 after 28 seconds with a **main-thread stack overflow**. The 8 GB
no-swap cgroup peaked at 2,986,639,360 bytes and recorded no OOM event.
The [compact receipt](nanoda-minimal-repro-190.json) records the exact
export roots, configuration, hashes, commands and both kernel verdicts.
A gzip copy is retained locally at
`tmp/bfs-palomar-repro-190/run-bound.ndjson.gz` (1,225,865 bytes; SHA-256
`42a4c694eaf0b0dff7ea6d4baeba6bcffa54c2463c7818eb2298719cd1056e64`).
It is omitted from the public proof archive; the listed export command
recreates it from the frozen source. The isolated `.111` workspace was
removed after byte-for-byte retrieval verification. This small export
reproduces the **pinned rc3 checker** failure. The full export is needed to
reproduce the remaining default-stack failure on current upstream NanoDa.

## Independent cross-check and scope

The official Lean 4.37.0-rc1 NanoDa 0.4.31 binary checked the **unchanged
rc3 export** with `stack_size_bytes=536870912`: exit 0 and 15,617
declarations with no typechecker errors. Its default 32 MiB worker stack
overflowed on the same export. The [accepted-checker receipt](nanoda-released-stack-172.json)
and [configuration](nanoda-released-stack-172-config.json) record the exact
binary and export hashes. This is evidence that the submitted mathematical
proof is independently checkable under that configuration. It is not a
Palomar protected-run result, and the checker reported a separate axiom
pretty-printing error after typechecking.

Palomar's [security policy](https://raw.githubusercontent.com/PalomarRegistry/PalomarSubmission/main/SECURITY.md)
uses the submitted toolchain's bundled NanoDa and treats an independent
kernel crash alongside Lean acceptance as a kernel disagreement for Palomar
to examine. We have not changed the submitted checker selection, disabled
NanoDa, or promoted either failed source experiment.

The upstream documents are not fully aligned on this point. As checked on
2026-11-25, [PalomarPolicy main](https://github.com/PalomarRegistry/PalomarPolicy/blob/28bd48b9b71bbb2a82c718ce761d5a4220ef8e60/CONTRIBUTING.md#L230-L232)
describes fixed verifier pins, while the currently published
[PalomarSubmission implementation](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/scripts/verify_submission.py#L2273-L2281)
and [security description](https://github.com/PalomarRegistry/PalomarSubmission/blob/14aa8d6b3c2f14a8540605e37144560b9a00e7e7/SECURITY.md#L220-L225)
select `nanoda_bin` from the submitted toolchain. Our local workflow template
pins that implementation commit. The open [Palomar issue #193](https://github.com/PalomarRegistry/PalomarSubmission/issues/193)
and [PR #200](https://github.com/PalomarRegistry/PalomarSubmission/pull/200)
confirm that a worker-stack change is under discussion; PR #200 says the
published profile does not set one. The policy wording is therefore not
evidence that a new checker or stack configuration has been deployed for
our candidate. A protected run or a maintainer-confirmed change is still
required.

## Palomar status on 2026-11-26

As checked on 2026-11-26, Palomar
[PR #196](https://github.com/PalomarRegistry/PalomarSubmission/pull/196),
[PR #199](https://github.com/PalomarRegistry/PalomarSubmission/pull/199), and
[PR #200](https://github.com/PalomarRegistry/PalomarSubmission/pull/200)
were all **closed without merging**. The protected checker still uses the
bundled NanoDa, and the published
[standard profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/046554302064b2c83c2b924bea6db87fc5900c68/verification-profile.json)
has no larger worker-stack setting. Palomar main now includes an
[operator-only AWS memory profile](https://github.com/PalomarRegistry/PalomarSubmission/blob/046554302064b2c83c2b924bea6db87fc5900c68/execution-profiles.json)
through merged PR #207. Its larger process memory does not increase
NanoDa's configured worker stack. The fresh
[exact-staged-commit comparison](../standalone-candidates-217.json)
again passed both kernels for ordinary BFS and reproduced the LexBFS
NanoDa stack overflow after Lean accepted the proof. Issue #193 remains
open. These facts supersede the PR status described in the dated
2026-11-25 analysis below.

## Upstream checker fixes checked on 2026-11-25

The pinned [Lean 4.35.0-rc3 release](https://github.com/leanprover/lean4/releases/tag/v4.35.0-rc3)
predates three relevant upstream
NanoDa changes. [PR #45](https://github.com/ammkrn/nanoda_lib/pull/45)
(merged October 11) fixes proof-irrelevance handling that could unfold
large proofs. [Issue #55](https://github.com/ammkrn/nanoda_lib/issues/55)
was closed by [PR #59](https://github.com/ammkrn/nanoda_lib/pull/59)
(merged October 21), which adds a quick alpha-equivalence check for a
family of stack and reduction failures.
[PR #78](https://github.com/ammkrn/nanoda_lib/pull/78) (merged October 29)
adds the `stack_size_bytes` configuration field, defaulting to 32 MiB.
The later checker passed our exact frozen export at 512 MiB, but still
overflowed at its default stack. These PRs do not establish that #55
was the cause of our particular private-induction failure. The still-open
[PR #71](https://github.com/ammkrn/nanoda_lib/pull/71) changes `infer_let`
handling; the bounded direct test below shows that it does not clear the
default-stack failure on our full export.

Open [PR #40](https://github.com/ammkrn/nanoda_lib/pull/40) addresses the
separate `Unable to print axioms` success-message error. Its proposed
message change would make a completed typecheck easier to interpret; it
does not repair the stack overflow or alter which declarations typecheck.

We also checked [PR #58](https://github.com/ammkrn/nanoda_lib/pull/58),
which removed a `has_fvars` guard in native Nat reduction, and the
follow-up [issue #61](https://github.com/ammkrn/nanoda_lib/issues/61),
which reports deeper stacks for some later-checker exports and proposes a
narrow `Nat.succ` guard. Our exact-export bisect below now identifies PR #58
as the compact-export boundary, and the narrow guard is also needed for the
full export on the rc3 source. PR #71 addresses a different `infer_let`
evaluation path and remains open.

The exact one-line current-master `Nat.succ` guard from that successful
trial is now retained as an [upstream-base patch](nanoda-upstream-succ-guard.patch)
with a [draft PR description](NANODA_UPSTREAM_PR_DRAFT.md). Both remain
local; no issue comment or PR was posted.
A [Rust-formatted variant](nanoda-upstream-succ-guard-formatted.patch)
passed all 54 current-master unit tests under the isolated `.111` guard.
The unmodified upstream master and formatted variant have the same 342
repository-wide `cargo fmt --check` diff chunks; the patch adds none.
The [test receipt](nanoda-upstream-guard-tests-203.json) pins both runs
and their recovered logs. The formatted patch also accepted the exact
frozen full export in a separate 8 GB, no-swap run: 15,617 declarations,
zero typechecker errors, 1,381,208,064-byte peak, and no OOM event.
Its [full-export receipt](nanoda-formatted-guard-full-export-204.json)
pins the unchanged export/configuration, source and binary hashes, check
log and retrieved evidence.

We built current NanoDa master `0da9f98` and that same master with PR #71
merged without committing, under an isolated 8 GB, no-swap `.111` scope.
Both binaries accepted the 7.66 MB frozen theorem export with zero
typechecker errors. On the **same 229,102,319-byte full frozen Comparator
export** and identical two-worker/default-stack configurations, both
exited 134 with a worker stack overflow after 19.15 and 20.86 seconds.
The full-export scope peaked at 714,919,936 bytes and had zero OOM events.
The [PR #71 comparison receipt](nanoda-pr71-comparison-194.json) records
the exact upstream commits, merged patch, binary and input hashes, individual
logs and resource checks. Its 41 evidence files were retrieved and hash
verified locally; the isolated server folder was removed. This test rules
out PR #71 alone as a remedy for this full-export failure. It does not
isolate which other upstream change made the compact export acceptable.

The narrow `Nat.succ` free-variable guard proposed in
[issue #61](https://github.com/ammkrn/nanoda_lib/issues/61) **did** clear
the full-export default-stack failure in a separate bounded test on current
NanoDa master `0da9f98`. The one-branch patch returned `None` before
`whnf` when the `Nat.succ` argument had free variables. On the unchanged
229,102,319-byte export and identical two-worker configuration, the patched
binary checked all 15,617 declarations in 18.85 seconds with zero
typechecker errors. The 8 GB, no-swap scope peaked at 1,386,086,400 bytes
and recorded no OOM event. The [guard receipt](nanoda-succ-guard-195.json)
pins the source, patch, binary, input, configuration, log, and retrieved
evidence hashes. This is a specific candidate checker remedy, not a result
from the rc3-bundled checker or Palomar's protected verifier. No BFS proof
source changed.

The rc3-bundled NanoDa source at
[`4c544ed`](https://github.com/ammkrn/nanoda_lib/blob/4c544ed4099c8227f07d5de77ad1e69fb0740a27/src/tc.rs#L396-L417)
already returns `None` for `try_reduce_nat` when the whole expression has
free variables. A GDB replay of that exact compact export captured repeated
`TypeChecker::def_eq` frames below `whnf_no_unfolding_aux`, followed by a
main-thread stack fault; the 8 GB no-swap scope peaked at 3,009,118,208
bytes and had no OOM event. This is an observed checker recursion failure,
not a proof rejection.

We then built the rc3 source and exact upstream commits on each side of
[PR #45](https://github.com/ammkrn/nanoda_lib/pull/45),
[PR #58](https://github.com/ammkrn/nanoda_lib/pull/58), and
[PR #59](https://github.com/ammkrn/nanoda_lib/pull/59). The compact frozen
export overflows before and after PR #45 and immediately before PR #58;
immediately after PR #58 it checks all 2,024 declarations with zero
typechecker errors, and it still does so on both sides of PR #59. Thus
PR #58's removal of the broad `has_fvars(e)` guard is the measured
compact-export boundary. It does not make PR #59 or issue #55 irrelevant to
other exports.

On the **pinned rc3 NanoDa source commit**, a minimal reapplication of
PR #58 accepted the compact export but the 229,102,319-byte full export
still overflowed a worker stack. Adding the narrow `Nat.succ` free-variable
guard from issue #61 to that same patch accepted both unchanged exports;
the full check completed in 19.25 seconds, checking 15,617 declarations
with zero typechecker errors at the default worker stack. The separately
reported axiom pretty-print error occurred after typechecking. The patch
trial's 8 GB, no-swap scope peaked at 634,548,224 bytes and recorded zero
OOM events. The [exact rc3 patch](nanoda-rc3-guard-199.patch) and
[source/hash/resource receipt](nanoda-rc3-guard-bisect-199.json) make this
candidate checker repair reviewable. Its 77 raw evidence files were
retrieved and hash verified locally. This was an independently built checker,
not the unchanged bundled binary or a Palomar protected run; no BFS proof
source changed.

The same pinned rc3 source plus exact patch passed `cargo test --locked`
(38 passed, zero failed; eight documentation tests ignored). Its released
checker accepted the upstream empty valid export with zero typechecker
errors and rejected the upstream `ProjFromProp` invalid export at
`infer_proj prop`, matching that fixture's `should_panic` test. The valid
fixture emitted the separate known `Unable to print axioms` pretty-printer
notice. The cached confirmation run used an 8 GB, zero-swap cgroup with
zero OOM events. The [test and control receipt](nanoda-rc3-guard-validation-200.json)
pins the patch, binary, logs, resource guard and recovered evidence. These
checks support the candidate repair; they do not establish checker soundness
or turn it into a protected Palomar pass.

The upstream PR search also found merged [PR #67](https://github.com/ammkrn/nanoda_lib/pull/67)
and open [PR #69](https://github.com/ammkrn/nanoda_lib/pull/69), which
optimize construction and checking of large mutual inductive blocks, and
draft [PR #86](https://github.com/ammkrn/nanoda_lib/pull/86), which addresses
recursive `Prop` elimination on current Lean master. Their stated scopes do
not target this `Nat.succ` reduction path. The exact-export guard trial,
not those PR descriptions, establishes the result above.

The 2026-11-25 pull-request recheck also covered merged
[PR #66](https://github.com/ammkrn/nanoda_lib/pull/66), which avoids
rebuilding unchanged applications, and merged
[PR #84](https://github.com/ammkrn/nanoda_lib/pull/84), which strengthens
universe, quotient, and recursor checks. Neither contains the narrow
`Nat.succ` guard from open issue #61. Palomar's open
[PR #199](https://github.com/PalomarRegistry/PalomarSubmission/pull/199)
generates a local reproduction recipe from a report; it does not change
the protected checker. The open Palomar PRs #196 and #200 remain as
described below. Thus the merged upstream PRs and pending Palomar PRs
have been checked as well as the issues; none is an official protected
acceptance of the frozen LexBFS export.

A bounded proof-shape trial factored the `run_bound` induction's numerical
inequalities into a private arithmetic lemma without changing its statement.
All 408 dependencies and the new theorem compiled with Lean 4.35.0-rc3;
the fresh imported Lean kernel accepted them. The exact 7,648,452-byte
compact export still made the rc3-bundled NanoDa abort with exit 134 and
a main-thread stack overflow after 27.72 seconds. Its 8 GB no-swap scope
peaked at 2,988,961,792 bytes with no OOM event. The
[source-bound trial receipt](nanoda-factored-cost-198.json) and retained
ignored evidence bind the alternate source and logs. The trial was not
promoted; factoring this arithmetic step alone is insufficient.

A further bounded source-only trial separated the actual stateful induction
from its large numerical conclusion. The new `run_le_budget` proves the
unchanged `run` execution's charge against a state-independent recursive
budget; a separate arithmetic induction bounds that budget by the original
`1048576 * (volume + 1)` expression. The public `run_bound` statement is
identical after whitespace normalization. All 408 dependencies and the
new module compiled warning-free under pinned Lean 4.35.0-rc3, and Lean's
default kernel accepted its 7,717,193-byte compact export. The same pinned
NanoDa still exited 134 with a main-thread stack overflow, at 2.98 GB peak
under an 8 GB no-swap scope with zero OOM events. The
[source-bound receipt](nanoda-runbudget-202.json) includes hashes of the
trial source, export, logs, and locally recovered evidence; the
[source patch](nanoda-runbudget-202.patch) applies to the frozen module.
This more substantial decomposition was not promoted. Further rearrangement of the
same theorem is not a demonstrated route to protected acceptance.

Palomar has an [open issue #193](https://github.com/PalomarRegistry/PalomarSubmission/issues/193)
for a separate rc3 NanoDa stack abort after Lean acceptance. Its open
[PR #196](https://github.com/PalomarRegistry/PalomarSubmission/pull/196)
would classify checker aborts as Palomar-owned crashes, but still failed
verification. Open [PR #200](https://github.com/PalomarRegistry/PalomarSubmission/pull/200)
would reserve worker-stack configuration for a maintainer profile; its
published profile sets no larger stack. Neither open PR clears our protected
gate as of 2026-11-25. A maintainer decision is still necessary.

The distinct NanoDa binary bundled with final Lean 4.35.0 was also tested
on the **same 7,662,297-byte compact export** under the same 8 GB,
no-swap guard. It exited 134 after 27.84 seconds with a main-thread stack
overflow and zero OOM events. The [final-4.35 checker receipt](nanoda-final-lean-191.json)
pins the binary, export, configuration and log hashes. This checker-only
comparison does not rebuild the proof under final 4.35.0, and it supplies
no reason to change the verified rc3 toolchain pin.

There is no basis for opening a duplicate NanoDa #55 issue. The remaining
publication gate is Palomar's protected checker configuration or a
reviewed checker upgrade. A maintainer report should carry the exact
frozen export hash, the successful default-stack rc3-source patch receipt,
and the successful 512 MiB released-checker receipt,
while asking Palomar to handle the bundled checker crash as a checker
disagreement under its policy. No issue or message has been sent.

We also tested compiling the frozen source under Lean 4.37.0-rc1 in an
isolated 8 GB job. The unchanged source stopped in two proof modules. Four
proof-only compatibility edits advanced the build to a fifth failing module;
neither kernel ran. The 4.37 toolchain bundles the same NanoDa binary tested
above at its default stack, so this incomplete migration supplies no reason
to replace the verified rc3 source pin. The [trial receipt](lean437-compatibility-trial-179.json)
records each build failure and the recovered log hashes.

The [Lean 4.36.0 build manifest](https://github.com/leanprover/lean4/blob/v4.36.0/src/CMakeLists.txt#L1072-L1078)
pins NanoDa source `4c544ed`, the same revision as the
[verified rc3 toolchain](https://github.com/leanprover/lean4/blob/v4.35.0-rc3/src/CMakeLists.txt#L1062-L1068).
This is a source-pin comparison. We have no checker run with the 4.36.0
binary. The [4.37.0-rc1 manifest](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/CMakeLists.txt#L1075-L1081)
pins the merge of PR #78, consistent with the default-stack overflow
and 512 MiB pass in the released-checker receipts.

Lean master at [`451d44e`](https://github.com/leanprover/lean4/blob/451d44ed52abdb609c4046cc576182216e422888/src/CMakeLists.txt#L1075-L1081)
pins a NanoDa fork for compatibility with recursive `Prop` elimination.
The fork's [`try_reduce_nat`](https://github.com/nomeata/nanoda_lib/blob/831ba4e661ab5af55a6b1dcf69fa86c0f81f1332/src/tc.rs#L405-L414)
still calls `whnf` on the `Nat.succ` argument without the free-variable
guard tested here. This source inspection provides no evidence of a fix
for the frozen export in a later Lean release.

## Requested disposition after publication

Once the corrected manuscript version and public proof commit are pinned,
please run the protected verifier on that exact commit. If the worker stack
overflow reproduces, please record it under the policy's checker-disagreement
path and determine a protected checker or stack-capacity remedy. The released
NanoDa 0.4.31 check with a configured 512 MiB worker stack already accepts
the exact frozen export; the rc3 NanoDa source plus PR #58 and the issue #61
guard also accepts it at the default stack. The protected rc3 bundle cannot be given the larger
stack configuration through the submitted Comparator file. These local
results should not be reported as Palomar acceptance or as a mathematical
rejection. We can supply the frozen export, two-change patch and raw logs.
