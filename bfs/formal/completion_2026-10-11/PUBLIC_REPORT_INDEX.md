# Evidence-checker indexing

The type/axiom reconciliation previously searched both complete logs separately
for every declaration. `public_report_index.py` now indexes type headers and
quoted axiom rows once. The validator still requires the same anchored type
header, exactly one axiom row, and the same allowed axiom set. Overlapping quoted
matches are preserved. Source/archive hashes, compilation receipts, resource
limits and kernel requirements are unchanged.

On the exact attempt-925 report, the old and indexed selectors return identical
results for all **1,327 named declarations**. The selector measurement was
**9.206 seconds versus 0.0281 seconds**. This measures metadata selection only,
not full verification or graph-algorithm runtime.

Eight additional cases check explicit headers, duplicate/missing rows, missing
headers, name prefixes, line anchoring, disallowed axioms, multiline axioms and
overlapping quoted candidates. The full comparison and log/helper hashes are in
[public_report_index_equivalence_925.json](public_report_index_equivalence_925.json).

This tooling change adds zero Lean statements. The shipped BFS/LexBFS maintainer
code, manuscript sources and runtime tables are unchanged. The historical
progress-field name `no_Python_or_manuscript_change` refers to that shipped
algorithm runtime and the manuscripts; proof and audit tooling are tracked
separately.
