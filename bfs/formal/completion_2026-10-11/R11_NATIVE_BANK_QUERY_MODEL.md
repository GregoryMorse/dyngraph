# Complete native bank-query candidate

This is a draft dependent on the accepted native composition component in audit 494.
Neither a saved draft nor its imports establish any proof credit.

The endpoint is the same `PhysicalBank.query`: incoming transfer and setup,
multiply-shift hash on the value register, query preparation and native lookup,
then the actual bank-return callback. The executable state contains the
existing 50 finite common-word registers. `BankState.Ready` requires ordinary
backend/cache and incoming-word representation; it contains no desired cost,
termination bound or reference answer.

The query has a state-only run using the existing state-only lookup, with a
separate counted profile and an erasure statement. Generic intermediate-result
lemmas prevent the checker from expanding the concrete ROM/program structure
while composing already established operation bounds. The concrete endpoint
instantiates every such correctness/cost premise with the actual components.

The proposed envelope is
`4*allowance + 561 + Lookup.factor*referenceLookupWork`, where the reference
work is the same `InteriorLookup.profile` on the physically prepared hashed
store. The fixed part includes 474 ingress operations, two setup callbacks,
57 hash operations, query setup/preparation and the return callback. It does
not include constructing the incoming bank or initializing the cached code.
The printed theorem retains the unsimplified sum; `budget_sum` identifies it
with this expression using generic natural-number arithmetic.

The incoming representation is an entry condition to this component. Actual
construction from controller/frame/packet words, code/cache bootstrap,
allocations, lifetimes and simultaneous RAM remain to be proved. This query
does not close the other bank operations, erase, controller, Core/Step/History,
graph expected time, whole-source/CI or manuscript/submission gates.

For the remaining bank unlink, the incoming 29 words and the loop's extra
depth register must be represented together. The next adapter should expose
all 51 CPU words. It must execute and charge the actual two-operation depth
initializer on an arbitrary incoming common word before requiring the loop's
data-depth invariant; defining a zero-valued prestate is not an initialization
proof. Retain the same physical unlink-chain target, explicitly charge any
additional initialization, and prove enclosing allocation/lifetimes before
promoting these finite inventories to a total-RAM bound.

The saved `BankDepth` and `BankUnlinkLoop` drafts now implement that adapter.
They expose 51 CPU words and impose no depth invariant at entry. They execute
the actual two-operation initializer before constructing the existing loop's
valid state, then compose the same complete physical unlink chain. The
separate profile charges these two operations in addition to the chain's
existing initialization; no initialization is supplied for free. The return
mapping preserves the incoming bank and records the final depth word.
These drafts are not verified until their own full audit passes, and are not
yet the complete bank-unlink API operation or a total-RAM theorem.
