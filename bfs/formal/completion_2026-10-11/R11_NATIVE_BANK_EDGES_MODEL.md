# Complete native bank unlink, plant and close candidates

These are unverified drafts dependent on audit 498. Saved source hashes and
screening do not establish proof credit.

The unlink endpoint composes hashed setup, the charged 51-register adapter's
actual depth initialization, the same native physical unlink chain, and the
actual return callback. The run uses the state-only loop; the profile and
erasure statement are separate. It targets `PhysicalBank.unlink` on the same
input and retains the final zero-depth statement. The proposed charge is
`5*allowance+1167+Unlink.factor*physical_prefix_visits`. This includes the
adapter's additional two-operation initializer as well as the chain's
existing initialization. No zero-valued entry register is assumed.

The plant and close endpoints compose the real setup/hashed fronts with
the appropriate actual kernel callback and return callback. They target
the same `PhysicalBank.plant` and `PhysicalBank.close`, with proposed fixed
bounds `4*allowance+531` and `4*allowance+474`. Kernel correctness uses the
existing proved direct physical-stack execution equality, rather than
assuming that the compiled and physical word bodies reduce identically.

The existing cache and incoming-register representations remain explicit
entry conditions. Constructing those incoming words and initializing code/
cache, charging allocations and proving simultaneous lifetimes remain open.
Put, erase/controller/Core/Step/History, graph expected time, simultaneous
total RAM and the final manuscript/source/CI/artifact/referee/submission
gates are not discharged by these candidates.

For the remaining put path, an additional draft checks preservation of a
selected existing scratch word directly from the backend program structure.
Its general execution lemma covers sequences and both branch outcomes;
source loads and destination-register writes are instantiated for the
scratch-address word. This does not yet prove preservation through the
complete hash/front composition or implement put. The intended payload is
an ordinary represented input word, not a supplied lookup answer or cost.
