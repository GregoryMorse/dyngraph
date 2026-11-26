# C02.2b: two actual lookup branches in finite RAM code

The two branch sites in `CPURoundRuntime.advance` now have finite programs in the existing `CPUTarget.Program` language. They execute the original guard, comparison and selected leaf programs. The checked results give full raw-state equality and exact selected-charge equality to the unchanged advance, on every raw hardware state. `RAMLookupAdvance.correct_cost` derives the original `allowance+665` bound from initial bank/CoreRep/Cache, with no desired result, cost or branch-outcome premise.

Lean 4.35.0-rc3 component source/type/axiom acceptance: check 949. [All five exact types, source interfaces and evidence hashes](R11_controller_branch_progress_949.json). The first source at 946 fixes every complete header and program definition; only proofs were repaired.

**C02.2 remains open.** This is a branch subcomponent, not a stored whole-loop or complete whole-history runtime theorem. No graph maintainer, runtime table or manuscript performance changed. Final fresh whole-source/imported-kernel and submission acceptance remain C10.

- C02.2a: finish the exhaustive inventory of actual host observations and decodes.
- C02.2b: implement the lookup and unlink outer loops and all remaining controller branches and returns.
- C02.2c: account for source/control creation or prove its elimination by fixed-code refinement.
- C02.2d: implement and charge the streaming history driver with a reusable current-edit buffer.
- C02.2e: compose the same actual resident startup, initializer and complete calls into that driver.
- C02.2f: prove complete accounting and compose the C02.3 ABI-work bound.
- C03-C10: graph binding, allocation/expectation, remaining LexBFS and corrected ordinary BFS, and final audit/submission.
