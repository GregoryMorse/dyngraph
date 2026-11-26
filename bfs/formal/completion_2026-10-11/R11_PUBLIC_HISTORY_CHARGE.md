# C02.1: selected cost of the actual initialized History

Lean `leanprover/lean4:v4.35.0-rc3` checked **10 new statements in four connected modules**. C02.1 closes at component source/type/axiom scope. C02 remains open.

| Completed composition | Statements |
| --- | --- |
| Measurement erasure to unchanged actual recursive History and preserved validity | 2 |
| Actual intermediate-state budget derivation,core-reference Trace and exact edit count | 2 |
| Actual initializer composed into measured History with derived cost and representation | 3 |
| Resident startup plus initializer plus History,measurement erasure and final semantic/cost composition | 3 |

The measurement threads the actual complete-call output into the next call and accumulates its selected executed charge,including the returned-frame reads. Erasure proves the full measured output equals the unchanged state-only recursive History. At every actual intermediate state,the existing call theorem constructs the next representation and proves the corresponding budget;no desired next result,cost or budget trace is supplied. The actual initializer and counted resident startup precede that same History,with their starting representations derived. A final theorem conjoins the selected cost report with the existing InteriorHistory.start output/frame/heap refinement.

The bound is **5*d+30*N+752+CPUInitializeFull.bound+budgets.sum**,with exactly one budget per edit and every budget equal to the existing CompleteCall bound at the corresponding represented state. The Trace fixes reference core transitions and returned frames. It does **not** fix every auxiliary physical-control field. C02.3 must prove the trace-sum domination by deterministic interior/ABI work or establish the needed invariance;this is not yet an asymptotic whole-history or expected graph-update theorem. C02.2 complete controller/source/host operations and allocated memory are also excluded. The shipped BFS/LexBFS maintainer code and manuscripts are unchanged; audit tooling is documented separately in PUBLIC_REPORT_INDEX.md.

Remaining obligations:

- C02.3: Bound the derived core-reference Trace sum by deterministic interior/ABI history work;discharge invariance or stronger refinement for auxiliary physical-control fields.
- C02.2: Implement,cost or eliminate source/controller construction and host observation/decoding/packaging/dispatch in the manuscript RAM model.
- C03-C09: Concrete graph loading/call binding,resize/registration,full expected graph time,allocated RAM and distinct ordinary-BFS algorithms and bounds.
- C10: Both corrected manuscripts,affected performance tables if code changes,fresh whole-source/imported-kernel audit,GitHub CI,public pin,referee and Palomar submission.

[Exact types,source hashes and evidence](R11_history_charge_progress_925.json).
