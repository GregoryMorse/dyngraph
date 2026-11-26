# Unverified next two-bank composition drafts

Historical pre568 prepared snapshot. Staging has run after accepted/validated567.
Current corrected sources/config/manifest are the matching
R11_native_owned_put_retention_candidates files one level up.569 passed all24
screening checks; complete audit is pending. Do not overwrite corrected D from
this snapshot or rerun the one-shot staging script.

OtherCounters7, ArgumentCapture3, RecordCapture2, Payload3, Put5 and ControlPut4
are twenty-four unverified
declarations, with zero proof credit. This batch is outside
audit567, outside D and outside the active candidate config. Do not stage it
until the enclosing controller-erase batch is accepted and validated.

It targets preservation of the untouched bank's two counter words through
context capture, found, inner erase and the actual enclosing erase. The complete
reference state is then equated to the physical erase outcome packed into the
selected bank, with the other bank's words preserved. This does not introduce
another erase procedure or assume an output/cost contract. It completes state
bookkeeping for a single call, not the two-bank algorithm itself. The executable
run_correct_packed target combines that exact full state with the actual run's
correctness/cache/ownership and selected-cost theorem, rather than leaving the
state equality beside a separate procedure. All remain unchecked draft claims.

Remaining two-bank composition must preserve the actual key/value operands
across calls. The owned fuel word may change after erase, counters may change,
and caller registers are overwritten by setup. Do not silently assume arbitrary
Operand meanings survive the first call. Implement/charge any needed capture
and track exact changed owner input. ArgumentCapture implements a source load
and move into an existing owned argument word, with the draft bound6. RecordCapture
executes it twice to retain the actual packet key/value in argument.capacity
and argument.initialized, with draft bound12. The original frame/packet/limit
are preserved in that specialized use; no new CPU words or uncharged capture
are claimed. The generic helper tracks a limit change if explicitly asked to
write argument.live; it does not assert enclosing-limit preservation for that use.

Both captures still need checking and use in the actual dual/transfer algorithm;
these drafts alone do not prove operand retention through those calls.
Payload executes an actual operand load and BackendActions.copy from value to
address, preserving incoming inputs and owned state. The draft bound is7:
at most5 source-load operations plus the existing two-move copy. It derives the
encoded payload equality required by the native put procedure; no future
payload/output/cost is supplied. Put drafts then compose the actual181-operation
preparation (174 incoming plus7 payload), native BankPut.profile and12-operation
returned-counter recording. The payload/input equalities required by the native
put theorem are derived from these actual programs. Runtime preparation is
let-bound once; proof-only readiness derivations are erased. ControlPut adds
actual outer refresh and targets SAME PhysicalControl.put core for stable key
and value operands, with cache/ownership/readiness and the complete selected
stage-sum charge. Its state/charge chain is the actual composed run. These are
unchecked claims until the whole batch is verified. Full both-bank
put/dual/transfer composition and failure-branch counter handling remain open.

Next dual design: use an actual raw put variant before returned-counter recording.
Its private counters stay unchanged through the actual success-tag test. The
failure branch therefore retains original counters as PhysicalControl.dual does;
the success branch records new-bank counters before old-bank erase overwrites
the returned packet. Prove both branches and operand preservation from these
actual calls. Do not assume failed puts preserve recorded counters, add a free
restore, or silently change the physical controller's failure state. This is an
implementation/proof obligation, not completed work.
Common-word controls/continuations, complete
controller/history, real graph binding, construction/lifetimes, total RAM,
expectation and all final paper/source/CI/artifact/referee/submission gates stay
open. No Python/table changes and no original goal scope reduction.
