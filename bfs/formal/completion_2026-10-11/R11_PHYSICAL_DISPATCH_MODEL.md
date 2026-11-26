# Prepared interpreter execution in the actual physical backend

This component changes the actual runtime definitions used by the physical
dictionary backend. It is not merely an import or an adjacent equivalence.
The accepted receipt specifies the current sources and checked statements.
Shipped Python, its measured performance tables and the corrected manuscripts
are unchanged by these formal-runtime changes.

PhysicalCaller.raw now calls CompiledDispatch.caller. PhysicalABI.raw calls
CompiledDispatch.ABI. StackPrimitive.atom's wordBlock calls the same dispatch
through its WordProgram translation. The existing finite phase worker and its
small-width stack fallback both use this changed atom, so word blocks always
reach compiled execution. The actual bank, Core, Step and initialized History
definitions remain on this path. Their existing correctness/representation
theorems are rechecked against these definitions using explicit result-erasure
interfaces where definitional equality no longer applies.
Physical dispatch calls `runPrepared`, the pure finite-PC/fuel loop. The separate
natural-number cost observer is related by `invoke_run` and is not executed by
the actual dispatch.

The interpreter has independently typed data words and finite control words.
WideMachine, WideCompile and WideInvoke generalize the preceding ROM machine,
preserving the original Store/scratch data widths. Dispatch constructs control
width as `data width + compiled Program size + 8`; an unconditional arithmetic
theorem proves that the produced program fits. This avoids an assumed ROM-fit
contract or reference-evaluator fallback. Arbitrary incoming Stores therefore
retain the old complete Store result, while the actual procedure runs the PC/fuel
interpreter. Physical caller/ABI raw-reference theorems and phase erasure compose
this result into the same physical Step and arbitrary initialized histories.

This is a typed logical machine. It does not yet encode the wider control words,
typed opcode fields and finite scratch/register banks into one common physical
word format and shared allocation. For the actual fixed source programs the
control padding is constant with respect to graph size, but the corresponding
common-word implementation, full catalog and allocation proof remain P04/P07
obligations. There is no claim about executing Lean's host closures in constant
time.

Preparation currently occurs per call in CompiledDispatch: source ABI/caller
translation, construction of the compiled image and ROM installation precede
invocation. The invocation-only 64-times-reference bound is not a bound for
that entire preparation-inclusive call.

ImagePreparation supplies an explicit observer for the control-image stage.
It follows the actual expression-cell traversal, both recursively compiled
branch images, copied left lists of every append, size/length scans used to
calculate addresses, and actual successive typed ROM writes. Erasure proves
its complete Prepared artifact equals the one used by invocation. Append costs
`4 * left.length + 1`; expression-cell emission and ROM installation each cost
`12 * length + 1`. The recursively computed image budget accounts for all
selected source-construction actions, including repeated scans in sequence and
branch compilation. These are declared source-construction units, not a finished
literal common-word allocator/decoder cost model.

For an already translated Program, image construction plus invocation has a
same-output theorem and the charge bound

    imageBudget + 12 * imageSize + sizeScanWork + 17
      + 64 * selectedBodyWork + 1.

That interface explicitly excludes the preceding ABI/caller-to-Program
translation, the additional WordProgram-to-ABI translation for word blocks,
external control-width calculation, scratch-need computation and scratch
initialization.
Their counters, the complete fixed-program envelope, and the preparation-
inclusive cost composition through actual initialized History remain open.

The old Physical*Cost observers still have output erasure to the changed runtime,
and their source-work comparisons and fixed-edit uniform-product average are
rechecked. Their numerical units remain the source/reference work measure.
They are not automatically an actual compiled-opcode or full preparation cost
bound merely because their output agrees. This distinction must remain beside
every resulting coverage claim.

Consequently the current result is actual backend execution/correctness
composition plus explicit typed image-stage construction accounting. The full
prepared-pipeline card is still in progress. Complete P04 shared-word code and
catalog representation, P05 literal primitive normalization, P06 preparation-
inclusive actual execution costs, P07 simultaneous total RAM and P08 graph/
certificate allocation interfaces remain open. Graph/query/raw-world and
per-prefix/per-update expected suffix bounds, ordinary BFS/manuscripts, global
registration/fresh whole-source kernel/CI and public artifact/referee/submission
remain open. Neither whole paper nor the Python implementation is verified here.

The audit rebuilds current component sources, checks exact theorem types and
allowed transitive axioms, and runs a fresh combined kernel replay including
pinned cached dependencies. It is not a fresh whole-project source rebuild or
an independent kernel implementation. Historical accepted snapshots, model docs
and receipts are preserved with their original scope and hashes.
