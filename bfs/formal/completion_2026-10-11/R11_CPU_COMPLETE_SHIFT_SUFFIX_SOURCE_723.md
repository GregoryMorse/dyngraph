# Complete actual shift suffixes:723

Eleven new statements in two modules passed under Lean4.35.0-rc3. The actual
emitted right suffix takes11 operations, including capture. The actual emitted
left suffix takes22, including mask read, bitAnd and capture. Both preserve
the full85-word logical CPU bank/outside-memory relation against the SAME
existing BackendShift.suffix/BackendLeftShift.suffix functions. Their memory
safety is discharged for these real routines; no future address witness is
supplied. Each uses the existing explicit standard unit-cost word-RAM shift.

The returned actual heap/register store and stored extra fields satisfy the
existing StackPrimitive reference results. The observational relation contains
only store/field contents and has an actual bank-installation instance. Logical
Cache preservation follows from the same existing source suffix proofs.
Physical hardware metadata Cache is not claimed: the surrounding target uses
stored logical metadata, restored by the checked native callback when needed.

Initial abstract-state representation, logical Cache and data-word operand
equalities remain explicit. These are input/value invariants, not desired
output or cost contracts. Deriving them after the actual operand setup is the
next obligation. Whole interleaved backend/controller refinement, finite stored
code/continuations/ownership/construction, same Core/Step/initialized History,
total RAM, graph expected time, ordinary BFS/both papers and final fresh-source/
imported-kernel/CI/public-artifact/referee/Palomar gates remain.

CURRENT_NATIVE_CHARGE_EXTENSION_723.json and its independent validation pin
the exact retrieved evidence:2 fresh modules/11 statements,69 exact reused
source/object pairs/390 statements,ALL401 types/allowed axioms checked. The
failed722 source/scope/manifest/logs are preserved. Retry723 changes only the
proof of three-block target composition; runtime definitions,theorem headers,
counts and all limits are identical. No recursion limit was raised.

This is a development screen with zero final-audit credit. Accepted641/3383 and
registered7370/2316 remain unchanged and are not additive with401. No shipped
Python, manuscript, benchmark or table source changed. Actual callers are
BackendHash.shifted and BackendShiftRegister.run; see the concrete724 task.
