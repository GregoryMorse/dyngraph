# Complete axiom-audit layout

`LNF/AuditAliases.lean` preserves the 200 existing audit aliases. The active
audit is executed as `LNF/AuditPart01.lean` and `LNF/AuditPart02.lean`; their
12,340 selectors retain their original order. `LNF/AUDIT_SPLIT.json` records
the original source hash, new part hashes and exact ordered-name digest.
`check.py` and both guarded verification routes run every part and aggregate
all output before applying the original admission, root, axiom and ledger
checks. No part is treated as an optional or sampled audit.

The separate baseline witness is also split, preserving all 9,974 selectors.
Its old report is historical evidence for the old source layout, not a fresh
verification report. Original flat files remain in Git history.

The name lexer now preserves apostrophes, including `entries_exact'` and
`straddle_a'`, and Unicode axiom names are no longer discarded by an
ASCII-only tokenizer. Missing/ambiguous output and every axiom outside the
three permitted Lean foundations are rejected.

Run the non-compiling selector/parser regression tests with:

    python -B lnf/formal/tools/test_audit_layout.py

This layout change does not close any mathematical proof obligation or
assert a fresh full LNF rebuild. The local/remote memory guards and pinned
Lean version are unchanged. Lake and verifier paths now resolve the current
`rfg_enum/formal` package rather than the retired manuscript-folder project.
