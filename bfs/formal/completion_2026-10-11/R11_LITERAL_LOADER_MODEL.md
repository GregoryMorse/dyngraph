# Counted literal image installation and its RAM frame

This checkpoint extends `R11_literal_execution_audit_receipt.json`. It proves
installation and execution in the same primitive model. It does not complete
source/image generation, allocation, backend/History composition, total RAM,
the expected suffix-time theorem, or either whole paper.

## Exact loader and composition

`WordHashCommonPrimitiveInstall.storeWord` executes two literal loads and one
RAM store. Its memory result is the existing RAM write and its trace has exactly
three primitive events. `fields` repeats this for an instruction's six encoded
fields, giving exactly eighteen events. `image` recursively installs the actual
compiled cell list and has the SAME memory result as `WordHashCommonImage.install`.
The trace length is exactly `18 * cells.length` for every incoming CPU bank/RAM.

`controls` installs the entry PC, stop and fuel with three further word stores,
each including its two literal loads: exactly nine events. The resulting
`ready` memory is the existing `WordHashCommonInvoke.ready`, not an assumed
loaded-code relation. Installing a compiled program therefore executes exactly
`18 * code_size + 9` primitive events.

`WordHashCommonPrimitiveInstalledCall.profile` runs this loader, then the
previously verified primitive loop on its actual output CPU/RAM state. Its
correctness and count are proved together, with the SAME compiled result and
at most `18 * code_size + 87 * selected_source_work + 17` events. Instantiation
on the actual shared 49-form family replaces `code_size` by its constructed
capacity `C`. The incoming pointwise state relation and compiler address fit
are explicit; no cost or height contract is substituted for these procedures.

`WordHashCommonPrimitiveCallBudget` constructs another finite sum `B` from the
actual ABI/caller source-work bounds of all 49 forms. Compiler selection and
source-work theorems establish `selected_source_work <= B`, and hence a single
allowance `18*C + 87*B + 17` for literal installation/control/run. The allowance
is a plain Nat independent of data width, selected entry, and incoming state.
It does not count descriptor generation, so it does not by itself prove a
constant-time complete prepared frontend or dictionary operation.

## What remains outside the counter

The literal image and loader program are parameters of the primitive execution.
The definitions construct them using the existing compiler, field encoding,
and layout helpers. This checkpoint does NOT verify or charge a word-RAM
implementation of those host-level construction functions. It does not charge
source trees, temporary compiled-cell/field lists, literal/bootstrap generation,
program allocation, or storage of the loader/bootstrap program itself.

Thus "installation plus execution" is the verified claim. "Entire preparation
plus execution" is not. The old source/typed preparation-inclusive mean cannot
yet be transferred to this counter by treating its missing stages as free.
Any decision to precompile/cache the fixed source family must be made explicit,
proved equivalent, and accompanied by its initialization and ownership costs.

## Access trace and frame theorem

`WordHashCommonPrimitiveFootprint.accesses` observes the SAME intermediate
states and branch choices as the primitive execution. It records read/write
addresses, rather than merely event categories. `memory_frame` proves that a
RAM word never written in that trace retains its incoming value.

For the actual literal loader, each cell contributes six writes. The complete
`ready` trace has exactly `6 * code_size + 3` RAM accesses, all in the code and
control intervals when the code fits. `ready_frame` derives preservation of
EVERY word outside those intervals. This is stronger than observing a few
selected fields; it is an actual operational frame property.

Instruction execution follows the preceding word-RAM primitive model. The
access trace concerns data RAM reads/writes of those instructions; the model
does not add a separate bootstrap instruction-fetch access to this trace.

The footprint bounds touched words, not simultaneously allocated words. It
does not instantiate an allocator, bound incoming ownership, account for source
or program descriptors, place a persistent global code catalogue/controller,
or prove the whole backend's peak memory. Those original obligations remain.

## Audit and unchanged scope

The receipt pins exact source files, literal theorem statements, allowed
transitive axioms, and fresh combined kernel replay on Lean 4.35.0-rc3.
Current component sources are freshly compiled with the same 384 pinned cached
project dependencies. This is not a fresh whole-project rebuild or an independent
kernel implementation. The registered inventory remains 7370. Python,
manuscripts and runtime tables are unchanged; graph/expected-time/CI/public
artifact/referee/submission gates remain open.
