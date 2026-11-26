# Raw API delivery cleanup

The accepted proof is in commit `20cf57e8f74a89059ecb507647ffa685435d735d`.
The final source/type/allowed-axiom/fresh imported-kernel receipt remains
[RAW_ENTRY_ACCEPTED.json](RAW_ENTRY_ACCEPTED.json): 662 modules, 3,308 checked
statements and 24 new results on Lean 4.35.0-rc3.

After verifying every byte in reachable Git, 110 middle diagnostic files
(20,798,867 bytes) and twelve empty directories were removed from the working
folder. Every source variant and original log remains recoverable through the
[immutable index](../history/segments/rawentry-14.index.json), its
[verification](../history/segments/rawentry-14.verification.json) and
[cleanup receipt](../history/segments/rawentry-14.cleanup.json). First/latest
freezes, accepted evidence, every physical Lean source and active draft remain.
[Recovery and acceptance revalidation passed](evidence/rawentryfinal_14/history_recovery_checks.json).

On the authorized server, 3,100,389,752 bytes of derived objects were retired
from fourteen terminal owned diagnostic folders after checking their exact
inputs and source hashes. Their sources, inputs and logs, the accepted canonical
cache and other research workspaces were preserved.
[Server receipt](RAW_ENTRY_SERVER_CLEANUP.json).

[Workspace checks](evidence/rawentryfinal_14/workspace_checks.json) found zero
BFS manuscript path findings and no other-project path findings in the checked
committed tree. Both private manuscript originals retain their pinned hashes.
All 9,701 physical BFS Lean files and checked archive members satisfy the
10,000-line limit. The largest is the generated final `PaperTypes.lean` at
3,314 lines. No line checker or resource safeguard was relaxed.

This cleanup changes no proof claim or historical receipt. Whole-paper and
whole-monorepo readiness remain unclaimed. No unrelated work, Git history,
remote branch or CI dispatch was changed.
