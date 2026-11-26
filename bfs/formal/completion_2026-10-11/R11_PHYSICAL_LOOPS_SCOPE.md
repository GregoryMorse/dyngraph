# Recursive physical data-RAM lookup/unlink and observed SP peak

`WordHashPhysicalLoops.lookup` and `unlink` execute on the existing single shared
RAM representation and finite-word SP. They call the actual bank word kernels
and physical stack push/pop/restore programs; their runtime bodies do not call
the logical lookup/unlink procedures to obtain completed results.

The physical procedures refine the existing logical lookup and `unlinkRaw`.
The proof accounts for packet-step preservation of the actual argument fuel
word, empty/nonempty pops, actual returned context, branch tests, register
restoration, and the returned heap. The caller SP is restored after unlink.
An old heap or a precomputed caller frame is not installed at return.

`WordHashPhysicalLoopTrace.trace` is a proof-only observer that erases to this
actual physical unlink. Its code/SP observers include actual push/pop/unwind
instructions. The proved bound is

    observed SP <= input SP + 4 * actual input fuel.val

The bound holds for the observed finite-word SP values without a supplied peak
estimate. With the representation, placement and nonwrap hypotheses and
`caller words.length + 4*fuel.val <= capacity`, the same trace refines the logical
result and satisfies `observed SP <= base + capacity`.

This is a shared data-RAM/SP result, not the whole simultaneous RAM theorem.
Continuation/control-frame storage and code-image/primitive normalization remain
separate obligations. The entry bank context, bank-before-stack placement and
actual fuel-capacity budget also need admission at the complete backend's calls.
Whole bank/compaction/migration/controller/Core/Step/History physical composition
and total state/scratch/capacity/continuation space remain open.

The next composition must retain the physical shared heap at ingress, rather
than replace it by a logical heap function whose reserved stack region may
differ. Query setup and unlinkChain must move actual word arguments; overwrite
and put must execute caller save/restore and reuse the now-refined loops.

The accepted receipt pins 18 loop and 10 SP-observer theorems, 519 rechecked
proofs, exact source bytes, allowed axioms and fresh combined kernel replay.
The 20 predecessor source modules remain unchanged. Global inventory is still
7370; whole-project fresh source checking, CI/submission and whole-paper gates
remain open. Python, benchmarks, manuscripts and full verification labels are
unchanged by this component.
