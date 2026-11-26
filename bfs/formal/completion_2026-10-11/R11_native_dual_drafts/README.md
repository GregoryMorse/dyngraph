# Actual two-bank composition drafts:27 declarations, ZERO proof credit

Ten Lean sources: RawPut3, RawControlPut4, CounterRecord2, DualGuard2,
DualSuccess3, DualAfterPut4, Dual3, EraseRetention1, EraseBoth3 and CapturedDual2.
They are unscreened, outside audit569,
and require accepted/validated put-retention before staging. The manifest pins
draft identities; it does not certify proofs.

The actual program performs raw insertion without private-counter recording,
tests the returned saved packet's answerTag using the existing native guard,
returns the raw state on failure, and records new-bank counters before erasing
from the old bank on success. It charges both branches, including the guard and
branch choice. The final candidate theorem targets SAME PhysicalControl.dual,
its complete state and acceptance result, cache, ownership and actual charge.

EraseRetention proves the caller frame/packet/limit/value/next survive actual
erase, and EraseBoth composes actual old/new enclosing erases against SAME
PhysicalControl.eraseBoth full state and selected operation charge.

CapturedDual executes the actual packet key/value capture before the dual call,
targeting the physical operation on the actual current packet fields and charging
the capture as well. The complete transfer load/missing guard remains open.

The key/value ABI uses existing owned capacity/initialized words (input.value /
input.next). Instantiating this ABI at all real clients and transfer/drain remains
open. So do common-word encoding of Boolean control/continuations, remaining
controller branches, Core/Step/initialized History, graph binding, total RAM,
expected runtime and all final gates.85 CPU words are not a total RAM result.

RawPut reuses actual incoming/payload preparation and BankPut.profile, omitting
private counter recording. RawControlPut adds actual outer refresh. The actual
CounterRecord reads returned counters before old erase overwrites the packet.
No free restoration, changed failure state, extra CPU words or allocation is
introduced. No Python/table changes; the full original goal remains open.
