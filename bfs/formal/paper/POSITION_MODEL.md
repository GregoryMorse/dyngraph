# Deferred position writes and deletion clears

This card supports `LEX:extra:cache` and `LEX:thm:complexity`, under `S01.model`
and `S03.maintenance`. [POSITION_CARD.json](POSITION_CARD.json) gives the exact
target and acceptance criteria. The source operations are `PositionStore.writeFrom`
inside `DeferredGlobal`/`DeferredOrder`, and `PositionStore.clear` on the emitted
bucket list in `CircularBucketTail`. Their order is write, then clear.

The model is pointer RAM with atomic word handles and a cursor over a represented
list. An extensional position map specifies dictionary contents; its functional
updates do not model host closures or copying the entire map. Input lists already
reside in that representation. Model-level creation, resizing, reclamation and
total space remain separately charged obligations.

There are two cost kinds. Scalar/control words include every cursor test/load,
rank increment and optional-value formation, request-argument move, and call/
loop control operation. An ADT assignment or erasure is counted separately;
its dictionary-internal work is not included in the scalar allowance.

| Scalar instruction group per iteration | Write | Clear |
| --- | --- | --- |
| Cursor tag load and test | 2 | 2 |
| Head and tail loads | 2 | 2 |
| Optional-rank value formation | 2 | 0 |
| Rank increment and cursor advance | 2 | 1 |
| Dictionary request argument moves | 4 | 2 |
| Request entry/return control | 2 | 2 |
| Remaining moves and loop control | 2 | 3 |
| Total scalar allowance | 16 | 12 |

Each loop also pays four scalar words for setup and four on terminal exit.
The finish wrapper pays eight more for its index arithmetic, bindings and
control. The proved allowance is `16*w+12*d+24` scalar words, with exactly `w`
dictionary assignments and `d` erasures, where `w` and `d` are the actual written
suffix and emitted-deletion lengths. These conservative allowances define
mathematical operation counts; they are not latency or processor-cycle claims.

`WriteRuns` constructs a bounded-rank execution from the input range. The clear
loop only walks its supplied list and removes keys. Both are fixed first-order
procedures. Structural recursion evaluates the mathematical loop; the modeled
program advances a cursor rather than allocating a call frame for every key.
Results and counters are logical observations, not runtime data structures.

`Within` describes valid positive stored ranks. Assignment preserves it when
the newly stored rank is in range, and erasure preserves it unconditionally.
This must hold after writing, while bucket cleanup still uses the intermediate
positions, as well as after clearing. Finite-word room is explicit; arbitrary
host equality and unbounded-natural arithmetic receive no unit-time promise.
The global encoding/address convention remains outside this local component.

`PaperPositionGraph` identifies the actual graph result's position field
with this same finish. The old maintained rooted order and computed new rooted
order derive the rank range. The proved deletion-stream identity and suffix
bounds derive `28*s+24` scalar words and at most `2*s` requests. A desired suffix,
output invariant, complexity bound or guessed deletion list is not an input
contract.

Expected dictionary time, other graph primitives and simultaneous modeled space
remain open. No Python, interpreter, ABI, compiler or concrete-allocation proof
is a target.

The accepted [position attempt 02](evidence/positions_02/result.json) checks
1,525 theorem statements across 295 source-bound modules, allowed axioms and
fresh imported-kernel replay including the generated audit roots. Eight paper
modules were freshly compiled. The other 287 modules have unchanged source and
object hashes from the prior all-source fresh rank audit; those hashes are
checked both remotely before reuse and in the local receipt validator. The
full project source rebuild remains a final acceptance gate.
