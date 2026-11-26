# Rank-array suffix procedures

This card supports `LEX:extra:cache` and `LEX:thm:complexity` under `S01.model`
and `S03.maintenance`. It costs the rank replacement actually used inside
`DeferredRank.update`, not an unconnected reference computation. The targets
and acceptance checks are in [RANK_CARD.json](RANK_CARD.json).

The standard model is pointer/array RAM. Vertex handles and list cursors are
atomic words. A cursor exposes a tag and, for a nonempty represented list,
its head and tail fields. An array cell contains a two-word optional handle.
An extensional heap map describes in-place memory; updating it does not copy
the whole array or evaluate an accumulated host-language closure chain.
Inputs already reside in those representations. This card does not make
their construction, initialization, allocation or resizing free.

The fixed iterative loops have the following conservative word allowances.
They include all scalar and control operations; there is no bulk-write primitive.

| Work | Allowance |
| --- | --- |
| Each loop's argument moves and entry | 4 |
| Terminal tag/count test and return/control | 4 |
| Nonempty write iteration | 16 |
| Nonzero-count clear iteration | 12 |
| Replacement's index/count arithmetic, bindings, entry/return | 8 |

The per-iteration decomposition is explicit. Unit instructions are word moves,
fixed-field loads/stores, bounded word arithmetic and a conditional or direct
branch; pair addressing includes the field offset. These are ordinary RAM
instructions, not calls to a host equality function or a bulk array operation.

| Instruction group | Write | Clear |
| --- | --- | --- |
| Cursor tag / remaining-count load and test | 2 | 2 |
| Head and tail field loads | 2 | 0 |
| Form the two-word optional value | 2 | 2 |
| Pair addressing | 2 | 2 |
| Two array-cell stores | 2 | 2 |
| Index/count arithmetic and cursor advance | 2 | 2 |
| Remaining register moves and loop control | 4 | 2 |
| Total allowance | 16 | 12 |

The constants are conservative model allowances, not cycle counts.
Thus the proved full call allowances are `16*length+8`, `12*count+8`, and
`12*(oldEnd-T)+16*newSuffix.length+24`. The selected legacy charge is preserved
separately; it is not silently renamed word time.

`WriteRuns` and `ClearRuns` specify bounded array executions. Each nonempty
rule requires a positive index at most capacity; the existence theorem derives
those local bounds inductively from the initial range. Structural recursion
evaluates the mathematical loop relation; the modeled program uses a cursor
and scalar registers rather than allocating one call frame per iteration.
Results, cost counters and execution derivations are mathematical observers.

`scalar_word_bounds` derives finite-word room for accessed pair offsets,
the final cursor and the count from `2*(capacity+1) <= limit`. Data handles and
input cursor addresses must also belong to the atomic word universe. The generic
semantic theorems do not assign unit runtime to arbitrary host values or
unbounded-natural arithmetic, and perform no modulo truncation.

`PaperRankGraph` identifies the actual graph result's rank field with this
same replacement. The old maintained rooted order and the computed new rooted
order derive both capacity bounds, while the actual remaining universe bounds
both old and new suffix lengths. No desired suffix, output invariant, scan
multiplicity or total complexity is added as an input contract.

The global word/address convention, all other graph primitives, complete
expected-time lift and simultaneous modeled space remain open. This card
does not verify Python, interpreter behavior, an ABI, compiler output or
concrete runtime allocation.

The accepted [rank attempt 03](evidence/ranks_03/result.json) freshly compiles
all 293 project modules and audits 1,500 theorem types and their axioms, then
replays the imported kernel closure including both generated audit roots.
[current_evidence.json](current_evidence.json) reconciles that exact source
freeze to local bytes. The full paper's complexity theorem remains open.
