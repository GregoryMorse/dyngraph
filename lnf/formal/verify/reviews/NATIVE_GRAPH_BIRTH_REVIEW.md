# Native graph payload births and pred constructor prefix

## Baseline and proof inputs

Preceding immutable verified checkpoint: 20261007T022626Z-cf11c850d65a,
commit cf11c850d65af070ee1280691d08fb702d0089e5: 435 sources/4297 roots.
Previous turn made verified progress with 48 registry/ordered-call roots.
Lean 4.35.0-rc3, compiler commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

Inputs are ordinary initialized graph/native representation, live aligned ranges,
scratch ownership and stable values. Object allocation responses may fail. A
successful primitive payload response supplies only a valid fresh object range
disjoint from current owners, not final fields, readiness, adjacency, history or
cost. Initial global allocation/heap/scratch facts are explicit even for a
vacuously empty receiver registry. Dictionary enumeration and assignment remain
API interfaces.

## Allocation, literal reset and shared insertion

SourceNativeSetRegistryBirth first allocates the actual 25-word object payload,
then performs the existing smalltable memset and five fill/used/mask/table/hash
stores, then inserts the native receiver record. Its allocation and six reset
primitive events are exposed. Initial allocation freshness derives separation
from every owned peer/scratch subview and absence of an old registered object at
that address. Literal reset fields derive the empty stored state and new receiver
readiness. Every old owned view/word and whole external table owner survives on
the SAME new heap. Initial peer metadata and storage consequently derive every
old receiver's continuing readiness. Fresh object and embedded subviews derive
post-insertion pairwise registry separation, in both directions.

Minimum reset does not initialize/certify type/refcount/GC/weakref state. Logical
uninitialized words represent the client projection, not physical allocator
zeroing. This is a payload primitive interface, not PyObject_GC_New or allocator
implementation completion.

## Finite graph birth prefix and failure

SourceNativeGraphBirthHistory binds the native insertion to the SAME graph
object record and dictionary reference. Source record freshness follows from
native freshness and the initial binding. Graph validity/readiness and global
native readiness are derived after each birth. Finite responses use each CURRENT
registry. None stops before reset, dictionary birth or another allocation.
Every emitted birth is completed; the failed payload response is a separate
caller stop, not a fabricated successful/failed source birth event. Thus the
existing API source trace of completed births has false method-failure flag,
while the native constructor may have an object-allocation failure.

Successful executed reference order is exactly the requested prefix, allocation
attempts equal successful births plus the one failing attempt, and attempts are
bounded by requests. Normal completion registers every requested role/node.
Every initially owned view/word is framed through the full birth prefix, including
an allocation failure after earlier successful resets. These are proofs from
actual effects and responses, not supplied successful output certificates.

## pred = {x: set() for x in succ}, then pred[y].add(x)

SourceNativeGraphPredBirthProgram uses the supplied dictionary vertex order.
The API pred dictionary initialization drops pred references while retaining
object records/native allocations; native dictionary allocation and actual
refcount releases are outside this projection. Native births construct actual
incoming references. All birth outcomes retain outgoing records/words and empty
incoming keys. Normal birth completion derives each incoming receiver reference.

Only that constructed born registry starts the add phase. The edge list is the
original successor table/key order, with ordinary endpoint closure in the vertex
dictionary. Valid stable query identities and primitive table allocator responses
construct the SAME native pred[y].add(x) calls, using current fields/heap each
time. Object-allocation failure starts no add; set-add failure retains its actual
partial write and stops before a later request. There is no supplied completed
per-node native history or final adjacency certificate.

SourceNativeGraphPredConstructor derives normal incoming membership:
key in pred[node] iff key is in the enumerated vertices and node is in the
original succ[key]. All outcomes preserve outgoing object records, native/source
result binding and shared separation. Actual emitted events project to the
existing SourceGraphSetRun, with object allocation failure distinguished from
set-method failure. Add-call costs use those actual calls and their count is
bounded by the original enumerated successor edges. Outgoing physical words are
framed through births; the preceding actual call frame/registry theorems preserve
outgoing peers during adds.

This is the constructor birth/add client prefix. Literal native set-next reads,
iterator object fields/creation and lazy scan/add interleaving are the next job;
no complete constructor iterator or machine-time claim is promoted here.

## Remaining and verification

Native dictionary allocation/slot/assignment/errors, object/type/refcount/GC
allocator, iterator creation/read interleavings, callback/exception/dynamic
values, allocator metadata/library/byte/compiler/installed ABI/vendor/binary,
integer/hash/equality/machine, copy/merge/clear/rollback and full implementation
remain open. Existing runtime/paper flags and all claim statuses are unchanged.
All prior corrected-paper arithmetic/backend/later-stage/correctness/empirical
obligations remain. Reducible first; the Goal stays active.

Full unchanged guarded audit passed at 2026-10-07T02:39:08.332292+00:00 with 439 Lean sources and 4337 declaration roots. All 40 new roots use only accepted logical axioms; all 4297 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and the pinned compiler commit match. Only four cost rows gain proof roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree, and original checker/hard-quota guards pass. Every existing runtime boolean and both paper flags are unchanged; both papers remain incomplete. Trusted Stop performs the immutable checkpoint audit after this turn.


Native current-word scan/constructor batch: six modules register 44 roots. Literal NULL/dummy/active key-loop paths read current initialized owned table words, retain short-circuit order and active return read, and project to SAME decoded slot scans from ordinary stored fields. Actual used/table/mask reads precede each scan. Graph reference uniqueness derives outgoing/incoming receiver distinction even for self-loops; SAME native pred-add effects frame outgoing words/whole-owner readiness and retain the actual physical cursor suffix on the updated shared heap. Complete row and nested execution starts from actual graph refs/records/current fields, constructs each scan then SAME native pred[y].add(x), and stops before another scan or vertex after failed add. Actual incoming object birth prefix starts this body; object payload failure starts no scans/adds. Normal output derives transposed incoming membership. All represented outcomes retain outgoing records, native/source result binding, shared separation and SAME source event prefix including the failed add's partial write. Body inspected slots are bounded by original enumerated outgoing allocated capacities C; key-word expression reads by 3*C, header word expressions by 3*setNext, body set-next calls by m+n and outer dictionary-next APIs by n+1, where n is enumerated vertices and m is their original successor-key entries. These are actual source word-expression/API counts, not generated machine loads or constant-time library/hash bounds. Ordinary initial live range/field/value/allocator facts derive the complete traces; no final frozen table, iterator history, frame or wanted cost/output certificate is an existence premise. Scope is conditional attached/stable iterator scan BODY at the aligned eight-byte client interface. Iterator-object allocation/si_set/si_used/si_pos/len fields, sticky size-mismatch and detached-next paths, iterator release/refcount/GC/exception/type, dictionary-slot implementation/errors, compiler/byte/ABI/source-binary/integer/hash/equality/machine/whole runtime remain open. NEXT: own fresh iterator payload and literal initialization, bind saved used/cursor/len/pointer words to these SAME scan bodies and derive guards/cursor writes/detachment/creation errors plus peer frames; then actual dictionary/refcount/GC/runtime and remaining full-paper work. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. Existing runtime flags, four cost-row statuses and both paper flags are unchanged; the Goal stays active. See [NATIVE_GRAPH_NEXT_REVIEW.md](NATIVE_GRAPH_NEXT_REVIEW.md).
