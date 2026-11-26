# Concrete dictionary probability dependency

This is S04.expectation work for `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`. It supplies a concrete
primitive law, not the whole expected suffix-update theorem. Exact acceptance
and remaining exclusions are recorded in `current_evidence.json`.

## Random experiment and word model

A hash key is a finite `w`-bit word. A seed is uniform among the `2^(w-1)` odd
multipliers. For `b <= w`, the hash takes the high `b` bits of the low-word
product. The computational model has low-word multiplication, logical right
shift, bounded-word equality and direct-address field/head-array operations.
This is not a unit-cost arbitrary-precision arithmetic claim. The hash-key
width is not itself a proof that every algorithm address fits; the global
machine-word/address convention remains S01 work.

Uniform means are stated exactly as finite integer inequalities
`sum(cost, seeds) <= C * number_of_seeds`. The denominator is positive, so
this is the ordinary uniform expectation bound without rounding. The seed is
retained across the entire request history. Linearity does not require
independent costs at different requests. The logical edit/read stream and
the semantic record sets are fixed independently of the hidden seed.
This is not expectation conditioned on seed-revealing timing observations.

## Concrete laws and actual programs

| Declaration | Exact content |
| --- | --- |
| `PaperHashUniversal.uniform_collision_factor_two` | Derives the factor-two pair collision count from odd modular permutation, dyadic difference distribution and window counting; no family-law premise |
| `PaperHashMean.bucket_mean` | Expected selected-chain length at most 3 for distinct word keys, at load at most 1 |
| `PaperHashChain.step_correct` | Actual selected-chain get/put/erase has the specified dictionary reply and new representation |
| `PaperHashChain.step_bound` | Complete scalar/control/field work is at most `1024*(selected_chain_length+1)` |
| `PaperHashMean.step_mean` | The SAME request has full word-cost mean at most 4096 |
| `PaperHashHistory.run_correct` | Actual finite execution derives its final dictionary representation and preserves uniqueness/word bounds |
| `PaperHashHistory.answers_seed_independent` | Hidden seeds change physical bucket placement, while represented logical replies agree |
| `PaperHashHistory.run_mean` | ONE retained seed gives mean at most `8192*(requests+1)` for the actual history |
| `PaperHashHistory.initialized_correct_mean` | Actual head clearing and that history compose, with correct final semantics and mean at most `16384*(capacity+requests+1)` |

The table is a direct-address array of shared linked bucket heads. `get` scans
only its selected chain. `put` and `erase` perform their actual selected-chain
walk and paid prefix reconstruction, followed by one head write. Global record
lists and their filters occur in representation propositions, not as a runtime
scan over the dictionary. Head clearing explicitly visits every allocated head
slot. Outside-capacity entries are a mathematical default extension of an
array; actual hash indices are proved in range.

`WellFormed` means duplicate-free keys and word-bounded keys/values. Its
preservation is proved from the actual edits. `LoadSafe` is the fixed-capacity
input domain: every computed semantic live count fits the specified capacity.
It supplies neither a cost nor a correct next state. The history proof derives
each next representation, then applies the concrete pair/bucket law. Starting
from a free empty table is separately labeled `from_empty_mean`; the composed
initializer pays its head-array work.

## Reused mathematics and proof scope

`HASH_MATH_EXTRACTION.json` binds the original arithmetic source bytes and the
new pure modules. Two finite-permutation lemmas and the multiply-shift counting
chain are isolated from the old backend imports. The backend register client
remains unchanged in its original supporting source. Namespace/import changes
and the selected/excluded declarations are explicit. All extracted modules
need fresh kernel acceptance; no old receipt is relabeled.

The current algorithms and counters remain the checked initialized LexBFS and
verifier procedures. This component does not yet instantiate their complete
word-encoded request execution in a dynamic dictionary. It proves a real
bounded-load primitive law and actual retained-seed dictionary execution,
rather than assuming the desired expectation in a structure field.

## Exact next instantiations

1. Derive the actual growth/shrink/load and rebuilding schedule, paying its
   work under the manuscript's exact per-call versus amortized quantifiers.
   `LoadSafe` must follow from that policy for the real execution.
2. Connect the already checked LexBFS/verifier requests and bounded key/value
   encoding to this concrete dictionary semantics. Derive seed independence
   from the client interface, including graph iteration; do not assume a
   desired request-count or total-cost bound in a representation contract.
3. Finish the global finite-history words/addresses and simultaneous model
   space, including old/new migration tables, inactive records and scratch.

These are existing S01/S04 exits. They are not Python/interpreter/compiler/ABI,
packaging or host-allocation proof obligations. Corrected component accounting,
ordinary BFS S05-S07 and final S08 remain separate. No whole-paper expected-time
claim or seventh whole-claim closure follows from this component alone.
