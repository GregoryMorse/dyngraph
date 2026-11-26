# Fixed loader plans and a constructed functional catalogue

Acceptance requires the exact-source receipt, fresh current-module source
build, literal types and allowed axioms, and fresh combined kernel replay
including imports. The preflight is only a failure screen. The 130 predecessor
sources and 384 cached dependency hashes remain unchanged. This is not a
whole-project fresh-source build or an independent kernel implementation.

`WordHashCommonLoaderPlan` has a width-independent instruction type: load a
literal Nat into x/y/z, copy the computed base or mask, add or mask with z,
and store through x from y. `execute` interprets this list directly. It calls
neither the raw compiler nor a loader-program specializer. Every instruction
emits exactly one existing common-word event, so the trace is the instruction
list mapped to its event and its length is exactly the plan length.

The value, field, image and control plan constructors have no machine-width
argument. Generic execution equalities identify their complete machine states
and event lists with the existing generated-field and raw-ready procedures.
The length bounds are at most 3 per value, 7 per emitted field, 42 per six-word
cell, and `42*raw_program_size+21` for ready installation. Literal casts occur
in the instruction semantics; raw data literals still use the already-proved
executed masking path. No code-equivalence or desired-cost structure field
is assumed to establish these equalities or event counts.

`WordHashCommonPlanCatalogue.catalogue` explicitly constructs the actual
49-entry source-family table of those fixed plans. It has no graph, width or
random-word parameter. `select_generated` and `catalogue_select` prove that
lookup returns the real constructed plan for every family entry, including
the case of repeated equal keys. The actual lookup procedure reports at most
one row test per row and hence at most 49 for this table.

`capacity` is a constructed finite sum of actual plan lengths, not a desired
budget field. Every family plan is bounded both by that capacity and by
`42*codeCapacity+21`. The number of operation occurrences is exactly
`capacity-1`. `structureNodes` bounds row/list and instruction constructors
by `98+2*capacity`. It excludes Nat payload representation and RAM-word or
pointer encoding; it is not the simultaneous RAM bound.

`WordHashCommonCachedPlan.prepare` actually runs the computed power/mask
initializer and supplies the explicitly constructed catalogue. `invoke`
selects a plan from that cached table, interprets it directly, and runs the
existing stored-word interpreter on the actual installed machine. Its body
does not call the raw compiler, build field descriptors, or build a nested
loader AST. `installed_matches` and `invoke_matches` relate the full installed
and returned machines and native-event counts to the accepted raw invocation.

`table_preserved` proves that calls return the same table. The initialized
family theorem instantiates the catalogue and metadata hypotheses using
`prepare`, rather than leaving an arbitrary valid-code contract outstanding.
Its projected store equals the actual SourcePreparation reference for all
49 forms. Native invocation events remain bounded by
`42*codeCapacity+87*familyWork+29`. Row tests are reported separately.

## Explicit exclusions and next representation work

The table is a functional read-only object. Construction and allocation of
the catalogue, code-ROM placement, word-encoded keys and targets, instruction
fetch/dispatch and catalogue reads have not been refined to shared physical
word RAM. An Entry equality row test is not yet a proved common-word load or
comparison instruction. Do not add the row-test and native-event counters
and call the sum a literal RAM time bound.

The no-reconstruction result concerns the raw compiler, field descriptors
and loader AST. Construction/allocation of bootstrap and control program
objects inside the inherited stored interpreter is still outside its native
execution-stage counter and remains an explicit obligation. This checkpoint
does not prove that every IR builder has disappeared from the entire call.

The existing metadata initializer's own bound is `6*dataWidth+8`; this does
not account for catalogue construction or give a bound for the complete
cached initializer. Per-call raw/compiler/descriptor/loader reconstruction
is eliminated from the functional cached invocation, but the remaining
initialization/storage obligation has not been declared free or discharged.
Native-event traces are mathematical instrumentation, not Python latency or
allocation measurements.

Next, encode Op tags, targets and truncated literal payloads in finite
common-word ROM, construct its address capacity and disjoint placement,
prove loaded-word decoding and instruction effects, and charge its actual
initialization, selection and reads. Carry the resulting immutable ownership
through real backend control/stack and the SAME complete Core/Step/initialized
History, then prove simultaneous total RAM and graph/suffix expectation.
Functional table preservation alone is not this physical ownership theorem.

The typed/source finite-product mean has not been promoted. Graph/query,
adaptive/raw-world/prefix, manuscript/full-source/CI, public artifact/referee
and submission gates remain. Production Python, performance tables and the
data-width random-word law are unchanged. No full R06/R11 or paper gate closes.
