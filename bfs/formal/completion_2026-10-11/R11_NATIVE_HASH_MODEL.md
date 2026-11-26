# Native hash composition candidate

This candidate receives no proof credit until its complete component audit
passes. It builds on the separately audited caller/fuel component; pending
candidate imports do not establish correctness or cost.

The candidate's final target is the same `PhysicalABI.hash`, hence the same
`InteriorHash.prepare`, on the same input store. It preserves the original
data-word width and its modular multiplication. It executes three stages:
salt-times-key into the argument start slot, data-width-minus-bits into the
argument capacity slot, then logical right shift into the query slot.
No supplied hash answer or desired-cost field is used.

`Operands` reads its left source and right register from the existing common
word RAM and moves their values into the existing x/y CPU registers. The
binary suffix executes multiplication or saturating subtraction, restores
the data-word mask, and captures the value. The complete binary-and-write
envelope is 20 operations. This includes source/literal generation, address
construction, loads, masking, capture and register write.

The physical hash already uses logical right shift as a word-RAM primitive.
The new `Shift.step` implements that explicitly on the existing finite CPU
register bank and charges one operation. Its mathematical semantics are
`floor(left / 2^amount)`, the same as the existing physical hash. This extends
the earlier common-backend primitive vocabulary by that one operation;
it does not count an arbitrary natural-number division or exponentiation
algorithm as constant time. The data embedding theorem establishes the
same shift result at the original data width. Capture costs one additional
operation. The complete load/shift/write envelope is 17 operations.

The proposed total hash envelope is therefore 20+20+17 = 57 operations.
The primitive count is an abstract word-RAM statement, not a cost theorem
for evaluating this Lean model. The CPU inventory and RAM layout are not
extended: shift writes an existing CPU register and preserves the snapshot,
ROM and directory cache.

Incoming source construction, catalogue/bootstrap initialization,
allocation/lifetimes, complete bank/erase/controller/Core/Step/History
composition, simultaneous total RAM and graph expected-time coupling
remain separate obligations. The fixed-seed hash law is not replaced by an
assumption about outputs. Whole-paper, shipped-Python, manuscript/runtime
table and submission claims remain unchanged.
