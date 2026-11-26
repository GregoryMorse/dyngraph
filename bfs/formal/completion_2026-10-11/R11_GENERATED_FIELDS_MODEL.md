# Executed cold metadata and generated field installation

The audit receipt is the acceptance authority for exact sources and theorem
names. Drafts in the earlier card's WIP directory remain historical,
unaccepted snapshots even where a later proof has the same module name.

`WordHashCommonColdWords` uses the existing primitive machine. Starting with
accumulator 1 and fuel equal to the small configuration integer `dataWidth`,
it executes multiplication by 2 and saturating decrement until fuel is zero.
Its invariant identifies the accumulator with the common-word encoding of
the relevant power of two. The constructed width proves the required values
fit. The final subtract computes the mask. RAM is unchanged. Every literal,
arithmetic operation, and loop test is counted; subtraction has two events.
This profile costs exactly `6*dataWidth+6` events.

`WordHashCommonMetadataMachine` adds two explicit common-word registers to
the previous eleven. Two executed transfers cache the computed base and
mask. `start` therefore costs exactly `6*dataWidth+8`. Ordinary primitive
programs operate on the original core and preserve those two cache words.
Cache reads and captures each emit one move event. `execute_erasure` relates
this counted execution to its state semantics.

`WordHashCommonFieldGenerator` constructs scalar, masked data, code-offset,
mask, register-address, and normalized scratch-address values. Offsets add
to the cached base; data values are masked with the computed mask. A field
generation executes at most three events and preserves RAM and caches.
The destination must differ from temporary register `z`. The combined
initializer/generator theorem instantiates the cache hypotheses with the
actual computed values and costs at most `6*dataWidth+11` events.

When present in the accepted receipt, `WordHashCommonGeneratedInstall`
connects generated fields to actual RAM writes. It computes the value in
`y`, computes `codeAddress pc field` in `x`, proves that address generation
preserves `y`, and executes the original primitive store. Its result is
exactly the existing `CommonRAM.write`; it preserves both caches and emits
at most seven events. The recursive field installer equals the existing
`CommonInstall.installFields` on the interpreted descriptor fields and
emits at most `7*n` events (42 for six fields). `describe_correct` maps
every existing typed cell, including every expression and branch variant,
to descriptors whose interpretation equals the existing opcode encoding.
The cell installer therefore equals `CommonInstall.installCell`. The image
installer equals `CommonImage.install` and emits at most `42*cell_count`
events. Cold setup plus one emitted field costs at most `6*dataWidth+15`
events. These are actual execution traces on successive states, not a
desired-cost structure hypothesis.

These units extend the previous primitive model by two private common-word
registers and explicit moves. They are mathematical word-RAM events, not
CPython timings or Lean evaluator costs. The small width, scalar payloads,
and static descriptor offsets are program inputs. Theorems about modular
words apply even without an in-range descriptor; interpreting descriptors
as real compiled instructions still requires the compiler correspondence
and its fits hypotheses.

## Open composition and ownership obligations

The image installer takes the existing typed cells as input. A descriptor
interpretation theorem for each cell does not account for constructing
those typed cells or descriptors. Width-independent descriptors for all 49
real source forms and their specialization to the existing compiler, and
full image/bootstrap construction and allocation remain uncharged. The
earlier literal loader remains the one composed with the stored interpreter.
The generated installer has not replaced that loader in the verified
whole-update pipeline.

Cold setup is O(dataWidth), not an O(1) update. Global initialization,
persistent cache lifetime, physical catalogue/controller placement and
ownership, input/source/program construction, allocator behavior, direct
outer control/stack, and the SAME complete Core/Step/initialized History
composition remain open. Thirteen explicit CPU words do not prove the
simultaneous total RAM bound. No typed/source finite-product mean is
promoted to expected whole-update time. Graph, query, adaptive/raw-world,
prefix, manuscript, full-source/CI, public-artifact and referee gates remain.
The embedded data-width random-word law is unchanged.

This checkpoint changes neither production Python nor runtime results.
It does not establish whole-paper verification or close R06 or R11.
