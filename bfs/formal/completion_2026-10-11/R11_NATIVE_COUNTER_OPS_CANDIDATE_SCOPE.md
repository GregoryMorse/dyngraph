# Candidate counter consumers and returned-counter updates

These six sources (55 declarations, including thirteen proof-factoring helpers)
remain unaccepted and have zero accepted proof credit.
They depend on the unchanged counter initializer currently submitted to audit521.
They are not part of audit521 and must not be credited by its eventual receipt.

CounterOps models a one-word move from a counter into the existing value CPU
register and specifies its effect over all55 CPU registers. Correctness uses
the actual counter representation, not a supplied future result. Existing
native source loads and captures update one selected physical-control counter
from an actual caller register at a charge of at most6 selected operations.

CounterResult loads the actual saved return packet's nodeTag/fuel words into
the selected old or new head/live counter pair, with at most12 selected
operations. The other pair and physical core remain unchanged. A composed
bootThenRecord procedure starts with arbitrary counters/depth and no initial
InputRep, initializes the control state, then records that return pair; its
target charge is36. It does not assert the entry packet is a valid bank return:
that validity and correct placement in control branches remain obligations.

CounterWrite moves a represented counter to the value CPU register, then
executes the existing native writeRegister procedure. It targets the actual
PhysicalCaller.write within the same physical control state at a charge of
at most6 selected operations. No new incoming/counter correctness is assumed.
The proofs target cache, incoming words, depth and payload-address preservation;
the selected physical caller register may change as specified.

ControlRefreshStage composes two counter writes (at most12 operations), two
native zero assignments (at most20), and a proof of the canonical refresh input
and erasure of the staged argument writes under the actual full ingress.
ControlRefresh then constructs all29 incoming words (at most174), invokes the
existing native refresh front, and proves readiness of the output from actual
callee correctness. The combined preparation bound is206, not the204 bound of
the earlier query preparation. fromBoot composes actual counter initialization
with that refresh, targeting the actual PhysicalCore.control constructor and
PhysicalBank.refresh on the same core. Its selected operation target is
24+(206+(474+allowance+allowance)). It needs neither initial InputRep nor initial
counter correctness; the existing physical core/cache readiness is a premise.
Depth and payload address are preserved. Incoming words are deliberately
rebuilt, so preservation of arbitrary initial incoming words is NOT claimed for
the composed refresh; only the appropriate stage operations preserve them.

These drafts do not complete control-counter mutation semantics, the dual-bank
branch proof, complete fixed-operation producers, enclosing frame-loader
binding, Core/Step/initialized History, construction/lifetimes, total RAM,
expected time or final paper gates.

In particular, refresh's canonical ports input sets argument.live to zero.
The preceding put-call wrapper reads its call limit from that register. A
correct refresh-to-put composition must therefore explicitly retain/reload
the enclosing limit from an owned CPU/RAM source, charging its actual moves
and lifetime, or instantiate a proved initialized static-configuration path.
It may not read the post-refresh zero as the original enclosing limit. This
is an unresolved source-binding obligation, not a premise discharged here.

ControlLimit drafts the concrete retention operators: a56th enumerated CPU
word, a native save from argument.live at at most6 operations, preservation
of that private word across the actual composed refresh, and an actual native
write restoring argument.live at at most6 operations. The restored physical
source is proved equal to the held word. No old private-word correctness is
assumed by save. Restore takes its embedding relation, which save establishes;
it is not an unexplained future-result contract. The private word's initialization
and move units are explicit; no existing interpreter RAM is reused. The initial
register's equality to the enclosing graph limit and the final save-refresh-
restore-put/erase composition still need proof. The retention operators alone
do not close the source-binding obligation above or add any accepted credit.
All operation units remain selected common-word operations, excluding
allocation and Python latency. No runtime tables or Python sources changed.
