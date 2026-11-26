# Composed certificate-machine word programs

Necessary dependencies of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`, within the existing
[machine card](MACHINE_WORD_CARD.md). This composes the actual
`PaperRecordingStep.machinePop`, `machineSplit` and `loop` source procedures.
It does not instantiate the grouping procedure or the whole update yet.

## One joint state and actual reverse frames

`PaperMachineWord.Rep` jointly represents partition links/owners, certificate
records and the cell map in the SAME dictionary. The certificate counter and
next partition slot are bounded scalar registers. Numeric closure includes
the previously derived cell-pointer range.

The remaining preservation direction is explicit: `PaperMachineFrame` proves
that actual owner-dependent member edits, finite batches, partition split and
front pop preserve bounded tag-7 fields. It uses the actual semantic reads
and derived pointer bounds. It does not assert safe keys for every arbitrary
hypothetical dictionary reply. These frames supply the unchanged certificate
and map representations at the next stage. The already checked record/map
frames preserve partition fields in the other direction.

## Machine pop and split are composed procedures

Machine pop executes actual map lookup, front pop, the empty test on its
returned partition, certificate pop and the map update. Machine split executes
map lookup, partition split, source-order certificate fork and the two map
writes. The map reply/default-0 derives the target handle's bound from old
map closure. Intermediate joint states, counters, numeric closure and final
source-state equality follow from the executed clients. Registers returned
by the actual certificate operation are the registers passed onward.

The source APIs' incoming vertex and source-cell arguments are retained.
Their semantic validity follows from the existing caller invariant, not a
new condition that pop must have returned the desired vertex. Raw refinement
also covers absent node lookup and the source's overwrite ordering; semantic
freshness preconditions remain with the existing high-level correctness chain.

Let r be the actual source certificate operation's request count. Exact
complete client-meter normalization is:

| Procedure | Scalar words | Dictionary requests |
| --- | --- | --- |
| machine pop | source words + 448r + 128 | source requests + 6r |
| machine split | source words + 448r + 192 | source requests + 6r |

The 448r/6r terms expand each abstract node access into seven actual field
requests. The additional scalar words pay actual map access/dispatch. From
these equalities and the existing computed source bounds, pop has at most
4,096 scalar words and 64 requests; split on k supplied hits has at most
`4096*(k+1)` scalar words and `64*(k+1)` requests. None of these bounds is an
input contract or an expected-time assumption.

## Finite grouped loop and register growth

The word loop processes the source's actual supplied group list. Each split's
returned registers feed the next iteration. List induction derives termination,
the source final joint state/registers and numeric closure. Executed source
branches derive certificate-counter growth at most twice the group count and
next-slot growth exactly the group count; a successful fork is not assumed.

For g groups and actual total hit mass m, complete loop allowances are
`8192*(g+m+1)` scalar words and `64*(g+m)` requests. The input groups and hit
mass are the source loop's parameters and their computed lengths, not a
manufactured execution trace. There is no runtime history log. The actual
grouping/owner-collection procedure still needs to instantiate this loop.

## Complete means and numeric domain

The SAME actual composed programs instantiate the retained-seed dictionary
law. Complete unnormalized uniform word means are at most
`33554432*samples width` for pop,
`33554432*(k+1)*samples width` for split, and
`33554432*(g+m+1)*samples width` for the loop. Division by the positive sample
count gives constant/linear expected word work. These deliberately loose
constants are proof allowances, not latency or benchmark measurements.
Layouts and costs may be correlated under ONE retained uniform affine seed.
The mean is unconditioned; there is no seed resampling, independent-call-cost
premise or timing-conditioned guarantee.

The explicit domain includes common represented logical contents/cursor,
bounded source cells/vertices/times, `7 < 2^bits`, `2*bits+3 <= width`, old
certificate/slot register margins covering the finite input, and the record
margin `old_count+64 < 2^(width-2)` for pop,
`old_count+64*(k+1) < 2^(width-2)` for split, or
`old_count+64*(g+m+1) < 2^(width-2)` for the loop. Numeric output invariants
are derived; none is supplied as a correct next state. Global finite-history
instantiation of these domains and simultaneous modeled storage remain open.

Actual grouping, full recording/replay and search/tree/graph/registration/cache
callers, corrected component accounting, ordinary BFS S05-S07 and final S08
retain their existing exits. The scope remains mathematical pseudocode and
word-model correctness/complexity; Python/interpreter/compiler/ABI/packaging
and host allocation are outside it.
