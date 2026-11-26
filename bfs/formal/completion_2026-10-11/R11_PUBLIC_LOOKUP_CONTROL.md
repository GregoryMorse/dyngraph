# C02.2b: lookup structured control, actual fuel and edge cost

The complete component passed source/type/allowed-axiom checks under Lean 4.35.0-rc3. It executes a finite CPUTarget block,tests its actual register words,and repeats on a fixed backward edge. Strict decrease is proved for the actual stored RAM fuel. The state-only run does not use a logical reference executor or a supplied future result/cost/termination contract.

`RAMLookupController.correct_cost` conjoins full equality with the unchanged `CPULookupRuntime.run`,the original physical lookup refinement,and a selected leaf/conditional/back-edge charge bounded by `(ROMNativeCall.allowance+679)` times the original visits,then the existing interior lookup work. The conditional edge was already charged;each continuing backward edge adds one.

The counter was factored over a generic Code value to avoid concrete kernel conversion. `RAMLookupCycle.profile_original` proves its literal original expression. The failed 950-961 approaches are retained;their helper compilation was never accepted as the whole component. The reviewed factoring preserves all15 original interfaces and the state-only run/finite code. All17 complete interfaces and definitions are frozen at962.

[All17 exact types,source interfaces and immutable hashes](R11_lookup_control_progress_963.json).

**Scope:** finite structured lookup control. Encoded source creation/placement and complete enclosing controller/history remain open. The new loop is not yet substituted through the whole resident history. This is not the expected graph-update time or allocated RAM theorem. No Python runtime or manuscript performance changed;final fresh whole-source/imported-kernel acceptance remains C10.

- C02.2a: finish the finite source inventory of all remaining actual host observations and decodes.
- C02.2b: implement unlink descent/unwind and the remaining decisions,reads and returns;lookup structured control is checked.
- C02.2c: source/control creation or fixed-code elimination,and encoded placement/footprint remain unproved.
- C02.2d/e: streaming input driver,actual resident startup/initializer/calls and composition into the same whole history.
- C02.2f: complete control/host accounting,then the C02.3 deterministic ABI-work bound.
- C03-C10: concrete graph binding,allocation/expectation,remaining LexBFS and corrected ordinary BFS,and final audit/submission.
