# D4 finite-domain proof card

Claim dependencies: `LEX:thm:complexity`, `LEX:complexity:probability`,
`LEX:extra:mixed_sequences`; existing obligations `S01.model`,
`S03.maintenance`, `S04.expectation`. This is item 1 of `D4_NEXT_TARGET.md`.
No new major obligation or implementation-refinement gate is introduced.

The complete target is `safe_from_input` in `GLOBAL_DOMAIN_TARGETS.json`:
derive the literal accepted `PaperRawHistoryModel.Safe` from bounds on the
**initial** six counters and five record-length fields, finite API inputs,
their word-sized labels, and one input-computable polynomial word margin.
There are no per-prefix numeric assumptions, next models, future represented
states, traversal counts, output, total-cost or space assumptions.

`need H n q` is the explicit formula
`2*H + 2097152*(q+1)*(degreeBudget(n+2*q+2)+1) + n+2*q+2048`,
where `degreeBudget n = n+2*n*n+1`. Derive this from actual counter growth and
the finite universe/degree envelope. Prove its polynomial bound and an explicit
linear-in-input-bit-width word choice; mere existence of a sufficiently large
word is not the exit. Compose the derived Safe with the existing history
theorem. Initializer input instantiation and simultaneous live mathematical
space retain their separate named dependencies until discharged.

The initial source/specification and nine semantic proof candidates were
drafted before this freeze; none had been compiled or accepted. The full
Safe target and polynomial target are frozen before further supporting proofs
and the first Lean submission. Preserve those initial bytes. Do not describe
this as a freeze preceding every draft proof. The frozen metadata's prose
says eight; its exact header inventory contains all nine. That prose count
is a clerical error and the original freeze remains unchanged.

The first frozen margin used `H` instead of `2*H`. Existing cell-tag encoding
requires doubling raw slot magnitudes. The separately pinned
`GLOBAL_DOMAIN_TAG_MARGIN_REPAIR.json` preserves the original and gives an
arithmetic counterexample to that original margin. This is a disclosed
mathematical margin correction, not a syntax-only change. No algorithm,
encoding, primitive-cost law or previously accepted theorem changes.

At most six submissions on this approach; a seventh needs a source-bound
review and concrete strategy change without resetting the counter. Use the
unchanged canonical source/type/allowed-axiom/imported-kernel driver for final
acceptance. Diagnostic compilation alone conveys no acceptance. Keep the
existing resource safeguards and source-size cap; retire verified duplicate
evidence after delivery. Do not expand into Python, ABI or allocator work.
