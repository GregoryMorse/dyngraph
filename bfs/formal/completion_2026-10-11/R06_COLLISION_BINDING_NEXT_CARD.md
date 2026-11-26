# Proposed next dependency review: bind actual charges to collision candidates

This card is not an active compiler allowance and does not close R06 or R07.
Enter only after the exact controller-composition candidate has passed its
source/type/axiom/kernel checks and been registered. Preserve attempt 3 and the
exhausted transfer/controller review; record a separate bounded review before
new compiler work. Both corrected papers and all remaining gates stay in scope.

## Required result

For each observed actual bank call, derive a bank/epoch identity, its capacity,
the selected key and a duplicate-free candidate-key list. Relate the existing
measured event charge to collisions on these derived candidates. Prove the
enriched observations are seed-independent under the already stated fixed edit
and matching decoded request metadata assumptions. Do not assume an already
valid output trace or an expected-O(1) cost field.

## Three concrete dependencies

1. **Payload and candidate transport.** Use the old physical slot relation and
   represented key/payload invariants to transport candidate keys across hashes.
   Prove permutation invariance of collision counts. For the second unlink in
   compacting erase, prove that the candidates after deleting the first key
   form a subset of the original bank's candidates. A common old-bank superset
   is sufficient if its size remains bounded by capacity; an exact transient
   hole-state candidate list is not mandatory. The subset bound must be proved.
2. **Actual call charge binding.** Reuse the actual query, put, one-unlink,
   two-unlink and plant work theorems. For each observed event, bound its actual
   work by explicit constants plus a collision sum on the derived candidates.
   Keep WordPut's repeated same-key searches in its proved charge. Keep the
   post-first-unlink candidate substitution explicit. A fixed conservative
   constant is acceptable only after checking every inequality.
3. **Epoch and controller composition.** Identify epochs by actual successful
   bank creation positions and lane ownership, not by equality of hash
   functions. Initial bank creation is epoch zero. Rejected preparation creates
   no bank; retirement keeps the surviving bank's epoch. Enrich the existing
   actual call observations, then prove erasing analysis metadata recovers the
   same sites and work charges. Derive prefix domains from actual preservation
   and retain the existing per-step site bound; do not build another update
   interpreter or substitute a total-history amortized bound for per-step work.

## Existing checked ingredients to reuse

- `WordHashBucketLookup.examined_collisions`, `bucket_length`, and `own_bound`.
- `WordHashBucketMean.weighted_collisions` and `bucket_visits_mean`: these still
  require a concrete finite collision premise; they do not supply it.
- `WordHashWordQueryProgram.represented_query` and `WordHashWordPut.refinement`.
- `WordHashWordErase.unlink_shape_work`, `two_unlink_work`, `unlink_shape`, and
  `plant_refinement`; `WordHashSlotPayload.unlink_observe` tracks deletion.
- The actual bank, transfer, batch and scheduled observers; the controller
  composition must be audited before it becomes entry evidence for this card.

## Exit evidence and retained obligations

Save literal theorem statements, exact candidate/source hashes, pointwise
charge constants and all residual premises. Run the unchanged admission/axiom
checks and a fresh bundled-kernel replay of the new roots including imports.
Register only after terminal/hash/resource evidence is recovered. Update the
itemized ledger and commit BFS work.

A concrete constant-word hash computation and finite distribution, valid
conditioning/adversary assumptions, graph-generated request instantiation,
expectation composition in manuscript parameters, simultaneous physical peak,
Python refinement and final whole-source/CI remain required. If a chosen hash
family has a collision factor greater than one, carry that factor through the
weighted mean theorem rather than asserting the existing factor-one premise.
