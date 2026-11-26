# Common-word loader instruction ROM and counted emission

Exact-source acceptance requires the full current-source build, literal
types, allowed axioms and fresh combined kernel replay including imports.
The candidate preflight reuses the hash-pinned accepted attempt 400 imports
only to find failures sooner. Its output is not used by the acceptance build.
The 133 predecessor sources and 384 cached dependency hashes are unchanged;
this is not a whole-project fresh-source build or an independent kernel.

`WordHashCommonROMLayout.layout d reserved` keeps the data width d, code
capacity C and scratch capacity S. It constructs address width
`d+C+reserved+200`, giving common width `2*d+7*C+S+reserved+300`. This is linear
in positive d for the fixed reserved size. The extra region starts at the
existing layout's `past`, after heap, source code, registers, scratch and
control. Its entire reserved extent fits below the common-word limit. Exact
address values and injectivity, disjointness from every old region and
preservation of the existing typed RAM representation by ROM writes are
proved. The source-family address-fit theorem is transferred to this layout.
The data-width random-word law is unchanged.

`WordHashCommonPlanCodec` encodes the actual six native loader operations
into six common words: opcode, destination, literal payload and three zero
padding words. Destinations x/y/z have indices 0/1/2 and opcodes are 1–6.
Literal payloads are common-word truncations of raw Nat constants. Decoding
does not reconstruct discarded high bits; the proved normalization theorem
shows that their absence does not change instruction state effects or events.
The corresponding width-independent scalar field descriptors are also tied
to the encoding.

`WordHashCommonROMInstall.nativeCode` concatenates the actual plans in the
49-form catalogue. Its length plus one is the constructed catalogue capacity.
ROM fields are installed by actual common-memory writes at
`past + 6*instruction_index + field_index`. Field and instruction addresses
are injective within the constructed bounds. The installer preserves typed
source RAM and proves every word of the actual installed code image loaded.
Fetch of a loaded instruction decodes to the same native state effect as
the original instruction, including the literal-normalization case.

The reserved size is `6*capacity+128`. The image writes six words per actual
instruction; the remaining directory/header reserve is not initialized here.
This is an actual shared-word RAM region, rather than the prior functional
catalogue constructor-node count. It is still not the simultaneous whole
algorithm RAM bound.

`WordHashCommonROMInitialize` emits the actual code words through the direct
fixed-plan executor. Each word executes five events: literal value, base
copy, offset literal, address addition and store. Each six-word instruction
therefore emits exactly 30 events. The wrapper first executes the existing
computed power/mask initializer on the same state. For N actual code
instructions its total native-event count is exactly `6*d+8+30*N`. Its final
RAM is exactly the actual ROM installer result, the complete installed image
is loaded, and the existing typed source state is preserved. No desired-cost
or preloaded-ROM structure field discharges these statements.

Ordinary definitions for the concrete code list and configured initializer
carry reduction hints to prevent the elaborator from expanding the entire
closed catalogue. Generic proofs explicitly unfold the definitions and are
then instantiated. Bodies remain available to the kernel; no admission,
new trusted principle, heartbeat/recursion increase or quota change is used.

## Remaining operational and global obligations

The actual cached caller still selects from its functional catalogue. It
does not yet fetch this RAM image to execute its code. The fetch/decoder
effect theorem is a semantic statement, not an executed primitive count
for address calculation, field reads, dispatch or a stored-word PC loop.
The directory, native-ROM consumer, immutable code lifetime through source
calls and their coupling to the cached invocation remain open.

The event count covers computed metadata and emitted RAM words. It does not
charge constructing the fixed initializer instruction list, raw source/
catalogue objects, their allocation or fixed bootstrap/control program
objects inside the stored interpreter. The initialized code image proves
storage and preservation for this arena, not all global ownership or live
allocations. These exclusions must remain beside the native-event bound.

Complete backend/stack/Core/Step/initialized History composition, total RAM,
graph/suffix/query/adaptive/raw-world/prefix expectation and all final
manuscript/full-source/CI/public-artifact/referee/submission gates remain.
The typed/source finite-product mean is not promoted. Production Python
and runtime tables are unchanged; no full R06/R11 or paper gate closes.
