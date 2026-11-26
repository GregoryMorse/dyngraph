# Unlink work-in-progress checkpoint

This is an incomplete proof-development checkpoint, not a verified unlink
component. The passing source pin remains attempt **778**, with **631 named
statements / 119 named modules / 874 dependency modules**. No new verification
credit is claimed. The full-paper goal remains active and incomplete.

The four candidate modules contain 20 proposed statements covering the actual
unlink flow, its state-only execution, selected operation charge and actual RAM
fuel decrease. Their intended scope is recorded in the candidate `REVIEW.json`;
those targets have not passed as a complete component.

Attempts 779–782 ran on the authorized `.111` server under Lean
`leanprover/lean4:v4.35.0-rc3`, with the existing 8 GB aggregate cap, no swap and
unchanged proof limits. Every attempt failed. Exact inputs, returned source,
complete compiler logs, transport metadata and archive hashes are retained in
the corresponding `R11_public_component_<attempt>` folders. The machine-readable
inventory is [R11_unlink_wip_782.json](R11_unlink_wip_782.json).

In attempt 782, `CPUUnlinkLeaves` and `CPUUnlinkFlowRefinement` compiled.
`CPUUnlinkAdvance` failed; `CPUUnlinkRound` was skipped. The failures include
branch normalization in the erasure proof and kernel recursion in the final
cost theorem. Named type and allowed-axiom checks for the complete candidate
were not reached. No imported-kernel audit was performed for it. A rejected
local reducibility change from attempt 781 was removed before attempt 782;
no override or proof-limit increase was introduced.

Next work starts at attempt 783, using the complete archived Advance compiler
log. Preserve the frozen runtime definitions, theorem headers and cost targets.
After completing this round, depth/descent, resume/unwind, the original prefix
and suffix, full unlink, enclosing controller/history composition, initial
representation construction, simultaneous RAM and expected-time obligations
still remain. Both manuscripts and final whole-source/kernel/CI/public-artifact
and submission gates remain open.

This housekeeping checkpoint launched no new research job. Attempt 782 is
terminal and its evidence has been retrieved. No Python implementation,
manuscript, runtime table or accepted source pin was changed.
