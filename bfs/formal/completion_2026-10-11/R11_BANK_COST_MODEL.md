# Enclosing bank operation costs

`WordHashPhysicalBankCost` composes the existing physical bank procedures,
including their setup, hash and return layers. Runtime definitions are
unchanged; profiles remain proof-only observers with output-erasure theorems.

Setup uses the actual materialized source view, caller ingress program,
argument moves and ABI setup program. Their executed body profiles are
reused, with 16 selected metadata-view/wrapper/control units. Hash adds the
executed hash instruction program and six control units. Return uses the
previous counted caller profile, including its two invocation/return units.
Refresh similarly counts ingress, load and ABI refresh bodies plus 16 units.
No heap scan or whole-heap copy is inserted by these profiles.

The uniform frontend allowance is `F = 4096`. Setup's existing body bounds
238, 13 and 98 give 365 with the selected wrapper allowance; the hash program
cost is 17, giving 388. Return's body bound is 34, plus two. Refresh is bounded
using its actual ingress and the fixed load/ABI code bounds. `F` is a
deliberately loose common bound, not measured runtime or allocation cost.

Let `R` and `P` be query/put factors from `R11_MUTATION_COST_MODEL.md`, `A`
the full unlink-chain factor from `R11_UNLINK_REFERENCE_MODEL.md`, and `u`
the kernel allowance from `R11_LOOP_COST_MODEL.md`. Set

`B = R + P + A + u + 16384`.

This bounds all three backend factors and `2*F + u + 16`. Enclosing query
and unlink add their hashed front, entire kernel, return and six control
units. Enclosing put additionally counts the actual replacement-word port
write as three units. The old logical bank profiles include the corresponding
backend work plus positive overhead. Therefore the complete selected bank
query/put/unlink charges are bounded by `B` times those logical profiles.
The existing logical-to-word comparisons then give `B*4096` times the actual
ABI-bank work measures used by the higher analysis.

The fixed plant and close WordPrograms retain their executed kernel charges;
their front, kernel, return and six control units fit in `B`. Refresh fits
in `F` and hence `B`. Positive reference work supplies the same multiplicative
logical and ABI-work comparisons for these three operations.

For all six operations, correctness and charge are combined over the same
incoming states. Query/put/unlink use the existing bank layout and the existing
physical/logical heap separation, not equality of whole heaps. Unlink retains
its existing derived-root/stack reservation requirement. Plant/close correctness
uses the existing layout; refresh uses the existing incoming bank-memory
relation. No supplied future operation-count or constant-time dictionary
contract replaces the child proofs.

The charge model remains selected abstract word-RAM operations. Metadata/source
views and wrappers have explicit selected allowances; full compiler primitive
normalization, readonly program/template ownership and simultaneous control
placement remain separate obligations. These are not Lean/CPython latency or
allocation measurements. Compacting erase, migration/controller/Core/Step/
initialized History totals, actual seeded expectation instantiation, total RAM,
graph/original-label/allocator/suffix coupling and expected full-update time
remain open. Global registration, fresh whole-project source/kernel/CI,
manuscripts and public artifact/referee/submission gates remain open. This
component does not finish R06/R11.
