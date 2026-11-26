# C02.3: actual resident selected cost versus deterministic ABI work

The complete endpoint passed its component source/type/axiom check under Lean 4.35.0-rc3. C02.3 closes at that scope; C02 and both papers remain incomplete.

The proof compares every actual CPU budget with the existing native budget for every physical-control state, then applies the existing deterministic ABI work theorem. Induction uses the actual continuations, actual initializer and constructed resident input. The final theorem conjoins the existing output/frame/heap refinement with the selected-charge bound. It requires no supplied trace, desired output, future cost or auxiliary-control equality. It does not prove auxiliary Trace uniqueness or bound every such Trace.

**Bound:** `5*d+30*N+752+CPUResidentABIWork.factor*(ABIResidentHistory.start.work+1)`. The factor is a closed universal Nat expression, independent of width, graph size and history. These are the existing selected primitive units; complete enclosing source/controller/host operations, graph loading, expectation and allocated RAM are excluded.

[All 43 exact types, unchanged interfaces and evidence hashes](R11_budget_work_progress_945.json).

- C02.2: implement,cost or eliminate complete enclosing source/controller/host operations in the paper RAM model.
- C03-C09: graph loading and concrete client binding,expected graph-update time,simultaneous allocated RAM,and corrected ordinary-BFS algorithms and bounds.
- C10: exact manuscript reconciliation,affected runtime tables,fresh whole-source/imported-kernel audit,GitHub CI,public pin,referee and Palomar submission.
