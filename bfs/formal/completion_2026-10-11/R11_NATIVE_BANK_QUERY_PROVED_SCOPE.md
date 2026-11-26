# Native bank query and charged 51-register adapter: acceptance scope

These results receive proof credit only with a passing
`R11_native_bank_query_audit_receipt.json`, including complete fresh component
sources, statements, allowed axioms and fresh combined kernel replay.

The complete native bank query executes incoming transfer/setup, actual
multiply-shift hash, the existing state-only query/lookup and actual return
callback. Its target is the same `PhysicalBank.query`, with the same input
heap/frame/packet/key representation. A separate profile has a proved erasure
statement. The operation envelope is
`4*allowance+561+Lookup.factor*referenceLookupWork`, retaining the original
lookup profile on the physically prepared hashed store. All intermediate
cost/correctness premises are instantiated with the actual component proofs;
no desired cost, termination bound or reference answer is stored in state.

The bank adapter retains the finite incoming-word bank while reusing the
existing backend/cache relation. The combined depth adapter exposes all 51
common-word CPU registers. Its readiness predicate constrains the bank but
does not constrain the incoming depth word: the word need not initially be
zero or an embedded data value. The actual two-operation native initializer
executes before the loop's data-depth invariant is established.

The adapter then executes the same complete physical unlink chain and
returns the actual final zero-depth word, preserving the incoming bank.
Its state-only run and separate profile have proved erasure. The profile
charges two operations in addition to the existing unlink-chain envelope,
including that chain's own initialization. Generic intermediate-result
lemmas combine actual count bounds without expanding the concrete program
or changing resource limits. This adapter is not yet the full bank-unlink
API operation, which additionally needs hashed entry and the return callback.

Counts use the existing abstract common-word RAM primitives, including the
explicit logical right shift in the accepted hash model. They are not a
running-time or allocation claim about evaluating Lean or CPython.

Already represented incoming words and initialized code/cache remain entry
conditions. Constructing them, charging compiler/program/control/allocation
work and proving simultaneous ownership/lifetimes remain open. The finite
51-register inventory is not a simultaneous total-RAM theorem. Remaining
bank operations, erase/controller/Core/Step/initialized History, graph
expected time, whole-source/CI, manuscript/runtime reconciliation, public
artifact/referee/submission gates remain. Registered inventory 7370 is not
increased by summing overlapping component audit counts.
