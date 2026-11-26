# Planning-time prechecks (R00)

Scratch scripts run while drafting the plan to avoid planning around false leads.
They are **not admissible evidence**: every erratum they touch must be re-derived
in its confirming round (Python reference model in R03-R05, Lean in later rounds).

| Script | Output | What it suggested |
|---|---|---|
| `precheck.py` | `precheck.out.txt` | E02: literal Algorithm 2 (with line 13 repaired) leaves component 2 reaching 3, 4, 9 after deleting (5,3) on the Appendix A graph. E04: literal line 17 visits 2^(k+1)-1 roots on 4k+2 vertices (LIFO), results still correct. |
| `datacheck.py` | `datacheck.out.txt` | E24: Figure 1 data has incremental < single offline at n = 2..5; the other two comparisons hold on all rows of all three tables. |
| `pages.py` | `pages.out.txt` | Published page numbers of key passages (first page 88). |

Run from `sccreach/` with `python -I evidence/planning/<script> <args>` (see the outputs for the arguments used).
