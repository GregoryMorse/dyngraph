# Next dependency review: retain actual bank-call inputs

Entry evidence: registered bank collision endpoint 7370, controller-site
endpoint 7347, and locally compiled epoch/history sources preserved in commit
24293865. The epoch/history source/type/axiom/kernel audit is pending; do not
use the proposed number 7389 as a passed checkpoint until its receipt exists.

The source review found a concrete information loss: `WordHashWordEraseSites.Event`
contains only a site (kind/key) and work. Its callers discard the bank's start,
capacity, installed hash, and pre-call memory/counts. Consequently the existing
site equality theorem alone cannot instantiate `WordHashWordEraseCollision`'s
bank means. Post-processing a kind/key list cannot recover that missing state.

## Collect whole bank calls and reuse their existing internal observers

Use analysis-only records for actual put/erase calls, retaining their complete
pre-call bank, start, capacity, hash, key, optional put value, and physical lane.
Keep the dependent capacity/hash relationship in the record. Define expansion
of a put record as its one existing put event, and expansion of an erase record
as the existing `WordHashWordEraseSites.events` applied to that exact call input.
This avoids a second refinement of individual unlink and plant operations:
the conditional whole-bank put/erase means already account for them.

Prove expansion equals the existing observer, rather than assuming coverage:

1. At bank/dual/transfer level, collect the destination put and source erase
   actually reached. The source erase input must use `installNew` of the actual
   successful put result. Transfer keys/values must come from the actual tail
   load and test. Rejected put and missing-tail branches contribute no later
   calls. Prove the old primitive-event charge is at most whole-call work.
2. At batch/schedule level, concatenate those records over the actual finite
   loop, with each recursive state taken from the actual transfer result.
   The second bank of a two-bank erase uses `installOld` of the first erase
   result. Derive its representation and coupling through the checked frame
   theorem; do not reuse the original memory by assumption.
3. At core/controller level, follow the actual normalized/prepared layout and
   edit branch. Prove expanded records equal the old controller events. Each
   call expands to at least one old event, so the existing 28N event bound also
   bounds the number of whole calls. Together with charge domination this
   transports the existing 3776N overhead bound without inventing a new cost
   machine or assuming efficient dictionary operations.
4. Lift to initialized histories. Attach lane epochs from the actual prepare
   birth/catalog construction, retaining the catalog lookup equality to the
   call's installed capacity/hash. Derive all intermediate representations and
   paired payloads from the old initialized invariant and actual preservation.
   Prove corresponding call records have the same epoch/capacity/kind/key and
   coupled pre-call banks; their memories, hashes, and work may differ.
5. Only then instantiate the existing conditional bank means at corresponding
   calls, using fixed reference candidate sets obtained from the paired bank.
   Establish seed-independent call positions and candidate keys before moving
   weighted sums across the trace. The epoch catalog must identify the actual
   seed sampled for each installed hash; a capacity match is insufficient.

## Checks and stop conditions

For each collector, expansion equality and actual successor-state use are
mandatory. A structure field asserting represented/coupled outputs, a supplied
future trace, or an existentially chosen unrelated reference bank is not an
acceptable replacement for those proofs. Preserve literal types, allowed-axiom
checks and source hashes, then audit the composed initialized root with the
bundled fresh kernel. The catalog/collector remains ghost analysis data and
does not establish physical-space bounds.

This design does not reset attempt 3 or its compiler allowance: eleven of
twelve collision/epoch commands have been used. Before implementing the above
multi-layer endpoint, record an explicit new dependency/obstruction review with
a bounded compiler budget and concrete exit root. Preserve the exhausted
earlier sixteen-command review and all failures. Do not silently spend the one
remaining command as an allowance for an open-ended chain of helper modules.

## Direct accounting composition review (2026-10-23)

`R06_call_composition_review.json` records the next proof decomposition.
`WordHashWordCoreCalls.bankwork_accounting` identifies the actual returned
`bankWork` field with the retained bank-call sum through the core;
`WordHashWordControllerCalls.step_accounting` carries this equality through
actual preparation and step. The history theorem observes the same successors
as `wordDrive`, with prefix domains derived from actual preservation. Thus the
accounting bridge is now an equality about the actual executions themselves.
The lower event-expansion lemmas remain available. This route does not import
or rebuild the older core/controller site modules that required remote work.

The locally checked initialized bound is measured word-model work at most
`2528*N + bank-call charge`, with at most `10*N` retained bank calls. Here `N`
counts dictionary edit requests, and the charge still depends on hashing.
Neither the expected bank cost nor the graph client's translation to the
paper's suffix parameters follows from this statement. The fixed coefficients
use whole-bank call accounting and are not a latency or speedup comparison.
Paired input correspondence above the scheduled layer and installed epoch
attachment are still required. The eight-command composition allowance is
spent, and its intended initialized-context exit root remains unimplemented.

The concrete constant-word hash family, its absolute collision factor,
graph-generated request independence, whole-update expectation in manuscript
parameters, simultaneous physical peak, Python refinement, and final
whole-source/CI remain separate required obligations. No claim gate closes on
the strength of this design document.
