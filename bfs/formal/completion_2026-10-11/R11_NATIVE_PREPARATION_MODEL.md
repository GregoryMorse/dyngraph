# Native caller and fuel preparation

This component receives proof credit only after a complete passing source,
literal-statement, allowed-axiom and fresh combined kernel audit. A passing
candidate screen is insufficient.

The caller bridge connects the existing RAM-selected native callbacks to
the same `PhysicalCaller.raw` and `PhysicalABI.raw` operations used by the
physical bank. It does not construct an incoming source record or initialize
the ROM catalogue. Callback cost remains the existing fixed `allowance`.

The scale program reads the scratch value, constructs the masked literal,
executes common-word multiplication and masking, then captures the result.
Its at-most-eight-operation bound includes literal construction and mask
access. Its output is multiplication modulo the original data-word width;
the larger common-word width does not change the data arithmetic.

Fuel preparation executes an actual read of the context's live count and
masked increment. Unlink preparation writes that value to the initialized
argument register, in at most 16 operations. Query preparation additionally
multiplies by five and increments before the write, in at most 30 operations.
`result_core` identifies these results with the same
`PhysicalCaller.compute` expressions, including `WordQueryProgram.budgetCode`.
The literal-width hypothesis is `7 < 2^dataWidth`; no desired cost, computed
answer or termination hypothesis is stored in executable state.

The primitive units are the existing common-word backend's executed
arithmetic, mask/base access, register read/capture, RAM load/store and
callback operations. They count abstract word-RAM work, not Lean evaluator
allocation or CPython latency. Initialization, input construction,
compiler/loader construction and enclosing allocation/lifetimes are outside
this component and remain explicit obligations.

The next candidates compose these programs with the setup callback and
lookup loop, and with the root-frame setup, native unlink loop, restoration
and head write. They are a separate audit target. Full bank, erase,
controller, Core/Step/initialized History composition, simultaneous total
RAM, graph expected time and final source/CI/manuscript/public-artifact/
referee/submission gates remain open. Neither paper nor shipped Python
verification follows from this component alone.
