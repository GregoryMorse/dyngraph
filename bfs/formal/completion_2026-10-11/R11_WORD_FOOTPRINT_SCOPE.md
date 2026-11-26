# Actual WordProgram footprints and shared-RAM instances

`WordHashWordFootprint.expression`, `condition` and `accesses` are proof-only
observers of the existing erased WordProgram execution. They include nested
loads, store destinations, actual intermediate states, and only the executed
branch. The runtime algorithms do not allocate or compute these lists.

`run_separation` proves agreement on a permitted region and preservation of
physical memory outside it, starting from equal packets and agreement on that
region. `store_run_separation` connects this result to the already verified
`InteriorStore.run`; `word_instruction_refines` connects that actual execution
to the single-RAM physical stack representation. These generic results require
admissible actual accesses; they do not assume an implementation is correct.

The access condition is then proved for actual programs, rather than left as a
supplied trace contract. `record_access` covers every guarded cursor case in
`WordHashWordRecordLoad.loadCode`. `field_access` covers both readCode and
storeCode for all four bank fields and every query case. All accesses lie in
`[start, start+7*cap)` with explicit nonwrap/literal-width premises.
`record_instruction_refines` and `field_instruction_refines` instantiate the
physical execution theorem for those programs. They prove that an existing
stack region is preserved when the configured bank ends before the stack base.

The entry context equality, bank-before-stack placement and capacity/nonwrap
premises still need admission at whole-bank and graph-client call sites. Other
head/record/unlink/insert/overwrite/compaction/migration kernels, complete
physical Step/History composition, primitive-cost normalization and simultaneous
peak remain open. The old physical stack module's stackOnly predicate still
excludes wordCode universally; this module proves specific wordCode cases and
a generic access-conditioned refinement, not universal admission.

The accepted receipt pins exact source bytes, all theorem types, allowed axioms
and fresh combined kernel replay including imports. The 22 new proofs accompany
466 rechecked proofs. The previous logical pipeline and physical-stack source
bytes are unchanged. This is an incremental component audit, not a fresh
whole-project source build. Registered inventory remains 7370. Python, runtime
tables, manuscripts and whole-paper verification labels are unchanged.
