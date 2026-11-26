# Initialized-entry lowering

The current implementation is `WordHashInteriorHistoryCost.startRaw`. Its
`initialRaw` now calls `WordHashInteriorInitialize.raw` instead of computing a
completed frame through `WordHashErasedHistory.initializeWords`.

The initializer saves the actual 79 caller register words, moves the raw input
word into a scratch register, executes halve/double/add-one modular arithmetic,
loads the current input frame and context words, and executes the lifted
`initializeCode` on the flat store. It reads the resulting frame before popping
and writing the saved caller registers back. It preserves the caller store and
logical word suffix; the auxiliary saved-address scratch cell may change.

The initializer intentionally has no resize-candidate validity guard. Its
result theorem covers every word width, preserving the predecessor's narrow
word behavior. Calling the guarded resize candidate here would require an
extra argument and could change the defined behavior.

Selected charges are 144 for the inner procedure, at most 1175 including
save/restore, and at most 1508 for the complete initial entry. These are logical
source-language charges, with context construction and returned frame reads
included. They are not host Lean execution costs or physical RAM/latency
measurements. The same initialized-history comparison factor 32768 and selected
finite-product mean `32768 * (62 + 3290994 * N)` remain unchanged. `N` counts fixed
external word edits, with independent uniform raw-word draws and the existing
width/capacity premises. This is not a complete expected per-update graph time
theorem.

Accepted evidence is identified by `R06_initialization_lowering_audit_receipt.json`;
only that receipt's passed result, source hashes, theorem types, axiom checks and
fresh combined kernel replay support the claims above. Earlier immutable
receipts and source snapshots retain their earlier scopes.

The next bounded card lowers `birthLane` tests and metadata installation in
`WordHashInteriorStepCost.executeRaw` / `executeProfile`. It must use actual
register words, extract the selected lane and installed frame before restoring
caller registers, preserve store/stack tails, and reprove the existing Step and
initialized-History result and SAME-reference cost chain. Merely adding another
module to AuditRoot does not establish pipeline placement.

Full R06, R11 and whole-paper gates remain open. Static template normalization,
physical stack/RAM ownership and simultaneous peak, actual graph-client
admissions, complete expected update time, ordinary-BFS closure, manuscript
reconciliation, fresh whole-source checking, CI and submission artifacts remain.
