# Loop-nesting forests

This folder contains the LNF implementations, shared workload/artifact
helpers, specifications and `formal/` proof project. Standalone dominator
research was relocated to [dom/](../dom/README.md) on 2026-11-11.

The audit harness is now [audit/](audit/) (formerly top-level `lnf_audit/`).
Formal verification scripts/reports/reviews are grouped under
[formal/verify/](formal/verify/README.md); the Lean module tree and guarded
runner keep their existing paths. No files were discarded.

LNF's fused `lnf_dom.py`, `lnf_profile_dom.py` and LNF-specific formal
dominance/bridge modules intentionally remain here. They are LNF dependencies,
not duplicate homes for the separate dominator paper. LNF manuscripts remain
in ignored `../lnf_paper/`; dominator manuscripts are in ignored `../dom_paper/`.

Existing frozen reports and historical log entries keep their original path
identifiers. No server retrieval/resumption or Lean proof change was part of
the relocation. See `formal/AGENTS.md` before LNF proof work.
