# Common-word physical stack and framed native calls

This component extends the immutable attempt-441 native loader/source call.
Acceptance requires fresh current-source, literal-type, allowed-axiom and
combined kernel checks. Preliminary screens do not accept proofs.

The executable state contains the SAME common-word RAM and eight additional
common-word registers: SP, four saved fields, cursor, address and value. The
finite inventory contains twenty-one registers including the previous
thirteen. This is the physical-stack adapter's inventory; the enclosing
controller's complete storage bound remains open. No payload list or second
heap occurs in the executable state. The existential typed state and the
old physical state occur in the representation proofs.

Actual moves connect those registers to the existing CPU. Actual common-word
loads/stores operate on the shared RAM; additions and saturating subtractions
are masked back to the original data width. The existing two-event
subtraction expansion is retained. Base branches execute two setup moves/
literals followed by one common-word comparison. Native callbacks execute
the accepted directory-selected RAM loader and stored source interpreter,
preserving the eight auxiliary registers.

The compiler refines supported `WordHashStackPrimitive.Code`, including its
actual base branch. Supported stack atoms have at most seven primitive
events; compiled code has at most `7*nodes(code)`, and each supported physical
stack instruction at most 56. An unsupported arbitrary `wordBlock` has no
compiler value: its proof index is `False`. The actual finite source bodies
use the native callback constructor. Whole-backend placement of these two
forms is a remaining instantiation obligation.

List compilation refines the SAME `WordHashPhysicalStack.run`; the proof
allows arbitrary old scratch temporaries and derives their irrelevance to
the physical core. It preserves the typed store, SP, saved words, cursor,
ROM, all 98 directory words and protected metadata as appropriate to each
operation. A compiled supported list costs at most `56*length`.

The actual caller inventory has 79 registers. Its existing save list has
79 instructions and its restore list 158. Their literal execution bounds
are 4424 and 8848 respectively. A composed executable program saves those
registers, executes the real native family callback on that returned RAM,
and restores via actual stack loads and register stores. Its result refines
the SAME physical save/source/restore sequence, preserves the native cache,
and costs at most `13272+native_callback_allowance`. Applying the backend's
stack-admission and memory-separation invariants to recover pre-call register
preservation remains part of backend instantiation.

These are deterministic common-word primitive counts for the instantiated
programs. Construction/allocation of the compiler, programs, bootstrap and
incoming auxiliary state remain outside those literal execution counts.
They are not CPython latency or an expected hashing theorem.

Still required: substitute this adapter and native callbacks into the SAME
complete bank/erase/controller/Core/Step/initialized History; encode and
initialize remaining direct controls/continuations; discharge construction,
allocation and lifetime obligations; prove simultaneous total RAM; connect
the complete charge to graph/suffix/query/expected-time results; and complete
whole-source, CI, manuscript, public-artifact, referee and submission gates.
No Python or runtime-table changes occur. No full R06/R11/paper gate closes.
