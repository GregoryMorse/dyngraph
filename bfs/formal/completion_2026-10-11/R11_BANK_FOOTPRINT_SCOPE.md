# Composed bank word-kernel footprints

`WordHashBankFootprint.Safe` quantifies over every intermediate machine, with
the fixed configured bank context. It requires all actual accesses to lie in
`[start, start+7*cap)`. It takes no valid-record invariant, supplied future state
or selected execution trace. Sequence and branch closure are proved against the
actual intermediate states observed by the previous footprint interpreter.

Guarded `storeAt` is proved safe for arbitrary read-free index/value expressions,
including indices whose arithmetic wraps. The guard checks the resulting word
index, so the address proof uses the actual checked value. The instantiated
programs cover marked/read/fresh/write head operations, record store, insertion,
overwrite suffix, unlink setup/clear/write, planting, query setup, packet step
and put completion. The primitive record loader and four-field read/write
proofs are reused unchanged.

A 27-entry finite Kernel inventory includes those actual Code templates, both
completion flags, all eight field read/write variants, and the literal answer
flag. Inventory completeness and length are machine-checked. This finite
source inventory does not yet prove code-image materialization or primitive
execution costs. The physical theorem applies the existing shared-RAM word
instruction to the actual Code of each catalogued kernel.

Entry context equality, bank-before-stack placement and word/capacity fit are
still explicit premises. Recursive lookup/unlink and whole bank, compaction,
migration, controller and Step/History physical execution must still be composed.
Those executions must discharge their entry admissions and simultaneous peak
space; import adjacency is not composition.

The accepted receipt pins 31 new theorem checks and 488 rechecked proofs, exact
source bytes, allowed axioms and fresh combined kernel replay including imports.
All previous logical-pipeline, physical-stack and primitive-footprint sources
are unchanged. Global inventory remains 7370; fresh whole-project source build,
full runtime/space/whole-paper labels, Python, benchmarks and manuscripts remain
unchanged by this component.
