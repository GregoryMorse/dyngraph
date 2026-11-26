# Native loader and source-interpreter composition

This extends the immutable attempt-435 physical directory/loader component.
Acceptance requires fresh current-source, literal-type, allowed-axiom and
combined kernel checks. A candidate screen does not accept proofs.

The executable callback first invokes the actual directory-selected RAM
instruction loop. It then invokes `WordHashCommonPrimitiveLoop.profile` on
the loader's returned core, retaining its protected base/mask. It never
executes the reference source or raw compiler as a runtime fallback.

The loader's returned memory is proved equal to the installed source image
and controls, with the private loader counter written separately. This
establishes the source interpreter's real code, stop, fuel and typed-state
premises. A typed instruction/path frame proof shows the actual source
execution preserves every RAM word at or beyond the old region boundary.
Consequently the entire native loader ROM and all 98 directory words survive
the composed callback, as do the two protected metadata words. The final
typed state and its store projection agree with the actual family source
and `SourcePreparation` semantics. No equality of unused CPU temporaries is
required.

The literal callback primitive count is at most
`46*code(entry).length + 87*selected_source_work + 25`.
The loader contributes its previously proved `46*length+17`; the subsequent
stored source interpreter contributes `87*selected_source_work+8`. The
uniform width-independent bound is
`46*PlanCatalogue.capacity + 87*familyWork + 25`.
These are executed word-RAM primitive counts, not CPython latency or an
expected hashing theorem.

Cold execution runs the actual metadata/ROM/directory initializer and then
this same native callback. From a represented typed input, its source result
is correct and its total count is at most
`6*d+8+30*nativeCode.length+490+allowance`.
The initializer establishes the callback's RAM and metadata premises.
Building and allocating the initializer and interpreter programs remain
outside these literal execution/emission counts.

The older functional `WordHashCommonCachedPlan.invoke` and the complete
backend/Core/Step/initialized History have not been replaced by this new
callback. The legacy receipt field `cached_invocation_consumes_this_word_ROM`
continues to describe that old caller; the new native callback has its own
explicit consumption and composition fields. Likewise the broader
`ROM_readonly_through_runtime_proved` field includes the enclosing backend
and stays false, while callback-wide ROM/directory preservation is proved.

Still required: substitute this callback into the SAME complete backend and
History, refine incoming control selection and continuations, charge source,
initializer/bootstrap/controller construction and allocation, prove shared
code/data/stack lifetimes and simultaneous total RAM, couple the complete
cost to graph/suffix/query/expected-time statements, and finish whole-source,
CI, manuscript, public-artifact, referee and submission gates. No Python or
performance-table changes occur here. No full R06/R11/paper gate closes.
