# Resume work-in-progress checkpoint

The passing source pin remains attempt **805**, with **701 named statements /
131 named modules / 886 dependency modules**. The new resume candidate is
incomplete and contributes no new verification credit. Whole-paper verification
remains open and the full goal stays active.

The two candidate modules contain eight proposed statements covering the
original pop, comparison and back-or-restore/kernel branches, state-only
execution, selected operation charge and actual RAM depth preservation.
Their `REVIEW.json` describes intended scope, not achieved verification.

Attempts **806 and 807 failed** on the authorized `.111` server under Lean
`leanprover/lean4:v4.35.0-rc3`, with the existing 8 GB aggregate cap, no swap
and unchanged proof limits. `CPUResumeLeaves` compiled in both attempts;
`CPUResume` did not. Attempt 806 exposed an erasure goal and recursion during
concrete composition. Attempt 807 fails parsing the proof-only binder `matches`,
with subsequent proof diagnostics. Renaming that binder is the first repair;
the composition must still be checked afterward. No new proof run was launched
for this housekeeping checkpoint.

Exact inputs, returned sources, complete compiler logs and transport metadata
are retained in `R11_public_component_806` and `R11_public_component_807`.
[R11_resume_wip_807.json](R11_resume_wip_807.json) records their archive and
compiler-log hashes. The draft source is byte-identical to attempt 807.
The complete named-type/allowed-axiom checks were not reached; no full imported
kernel audit was performed. Both jobs are terminal and their evidence is local.

Next work begins at attempt 808, preserving runtime definitions, theorem
headers, both branches, proposed cost targets and existing limits. Resume,
unwind and complete unlink composition remain unfinished. All six original
deliverables, whole-update runtime/space refinement, both manuscripts and final
source/kernel/CI/public-artifact/referee/submission gates remain open.
