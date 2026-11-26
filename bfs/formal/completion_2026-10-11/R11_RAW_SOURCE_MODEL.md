# Raw source programs to encoded RAM and the stored interpreter

The exact-source receipt is the acceptance authority. This extends the
accepted 127-module invocation/template development without changing any
predecessor source. The candidate preflight is diagnostic; acceptance still
requires the full fresh current-source build, literal types, allowed axioms
and fresh combined kernel replay including imports. Cached dependencies
remain separately hash-pinned; this is not a whole-project fresh-source build.

`WordHashCommonRawCompile` compiles the width-independent source-template
program into raw cells with Nat control offsets. Specializing this actual
output equals the existing wide compiler output. Its output length equals
the program size, independently of machine width. Structural proofs bound
every next/branch target by the supplied program extent; the family instance
derives this property for the actual compiled 49-form templates.

`WordHashCommonRawFields.describe` converts each raw cell into six existing
generated-field descriptors. It has no width argument. Data literal Nats
remain raw and pass through the existing executed low-bit masking. Control
values use the derived bounds and the actual family address-fit theorem,
so their encoding agrees with the narrow control words. Register/scratch
addresses use the existing generated-address paths and normalized slot
selection. The interpreted fields equal the actual encoded specialized cell.

The raw cell installer executes the existing field generator and RAM stores.
It refines `CommonInstall.installCell`, preserves both computed cache words,
and costs at most 42 events. The recursive raw image installer refines
`CommonImage.install` on the actual specialized raw cells and costs at most
`42*cell_count`. No desired-cost field or representation invariant supplies
those event bounds.

`WordHashCommonRawReady.ready` compiles the raw program, emits its raw field
image and executes generated control initialization. Its RAM equals the
existing typed compiler's `CommonInvoke.ready` RAM; its emission/control
trace is bounded by `42*raw_program_size+21`. `warm` feeds its actual resulting
machine to the same stored-word interpreter. Full typed RAM representation,
including scratch and PC, and cache preservation hold, with bound
`42*raw_program_size+87*selected_specialization_work+29`.

The family theorem instantiates all size, target and address-fit obligations
for the actual 49 source forms and equates the actual final projected store
to the existing `CommonSource.reference` / `SourcePreparation` result. Its
constructed warm allowance is `42*codeCapacity+87*familyWork+29`. The cold
wrapper first executes the existing computed power/mask initializer on the
same state, discharging both cache-value hypotheses and adding exactly
`6*dataWidth+8` events. It is one-time O(dataWidth) work, not constant per update.

## Remaining construction and global obligations

The runtime invocation no longer takes a typed program or typed cell list.
It does take a width-independent raw program. Evaluating the source-template
compiler, traversing the raw compiler, constructing descriptor and loader
program objects, static size/offset arithmetic and finite-word immediates,
and allocating/deallocating these objects are not charged by this event
counter. The exact field-emission charge must not be described as a charge
for building the emitter. These costs require an executed construction
model or an explicit initialized cached-family replacement with proved
construction and ownership/lifetimes.

The control helper uses the word encoding of the static raw program size;
the instantiated fits theorem proves its value is that same size. This
does not claim its program-object construction is cost-free or accounted.

Persistent catalogue/controller placement and global cache lifetime remain
open. Per-invocation cache preservation is not that global ownership proof.
Direct outer backend control/stack and the SAME complete Core/Step/initialized
History must use the raw invocation before whole-backend cost or expectation
follows. Simultaneous total RAM, allocation, graph/suffix expectation, query,
adaptive/raw-world and prefix coupling remain open. The typed/source finite
mean has not been promoted to literal whole-update expected time.

The units remain common-word primitive events with two explicit protected
metadata registers, not Lean evaluation cost or CPython latency. Production
Python, runtime tables and the embedded data-width random-word law are
unchanged. No full R06/R11 or paper gate is closed; manuscript/full-source/CI,
public artifact, referee and submission obligations remain.
