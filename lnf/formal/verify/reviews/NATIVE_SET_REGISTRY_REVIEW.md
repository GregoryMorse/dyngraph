# Native shared-registry and ordered graph calls

## Baseline and audit scope

Preceding verified checkpoint: 20261007T020219Z-61a73d54700a,
commit 61a73d54700a923d3dd9aa5b18b48a2bbf36e22b: 428 sources/4249 roots.
The subsequent immutable audit failed on missing audit-root registration
for the six new modules. Those roots and the new ordered-call module are now
registered; no checker or resource guard was changed.
Lean 4.35.0-rc3, compiler commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

## Selected table geometry and shared registry

SourceNativeSetTableGeometry exposes the actual selected destination: original
table with unchanged length, embedded smalltable with eight slots, or a fresh
payload disjoint from every initial owned view. The actual allocation response,
computed capacity and existing selected native driver derive this geometry.
SourceNativeSetCallGeometry composes it with every stored call branch.

SourceNativeSetRegistry stores all receiver descriptors against ONE allocation
list and heap. Each call writes only its receiver descriptor and uses the SAME
result allocation list/heap. Initial field/storage/scratch readiness and pairwise
range separation are ordinary inputs. Fresh destinations use allocator freshness;
embedded destinations use object subviews; retained destinations use initial
separation. These cases derive post-update separation, including both directions
of every pair. No desired post-update separation is an existence premise.

SourceNativeSetRegistryCall internally obtains actual detailed write frames from
the earlier literal lookup/prefix/rebuild driver. It derives all other receiver
fields, counts, whole external owners and readiness on that result heap. Normal
current-receiver readiness gives global continuation readiness. Allocation error
keeps its partial add and framed peers. Generic coarse phase paths alone do not
certify arbitrary body writes; the ordinary-input existence theorem derives its
effect witnesses from the actual constructed calls.

SourceNativeSetRegistryHistory constructs finite calls from ordinary valid
requests and initially registered objects. Registry domain is preserved through
updates. Error stops before another request. Normal prefixes stay ready, every
returned registry stays separated, and cost-list length equals completed native
branches plus the one failed call, bounded by request count.

## Actual graph references, records and ordered calls

SourceNativeGraphSetCall binds each existing graph object record's returned
stored state to its actual native receiver descriptor. The referenced role/node
selects the receiver. The SAME native call supplies the existing source call,
result, allocator response and cost; native and source record writes preserve
this binding even on a partial allocation error.

SourceNativeGraphCallHistory constructs finite ordered graph calls and emits
source events using each CURRENT native receiver. A step contains both actual
native and source transitions with the SAME result and exact record update,
not an assumed successful output/frame/history/cost. Initial source validity,
source readiness, native readiness and binding give finite execution. References
remain unchanged, so registered later calls remain available. The caller stops
on either allocation failure or remove-missing method error, including a normal
native discardMissing branch that the remove API reports as KeyError.

The literal request list calls succ[a] with b before pred[b] with a. Its existence
theorem has no a != b premise, so it includes self-loops. Every emitted event is
an executed call; no allocator response or source event is invented for an
unexecuted suffix. Normal runs derive global native/source readiness. All returned
runs retain native/source binding and shared separation, project to the existing
SourceGraphSetRun on their actual event prefix, and have equal event/cost counts
bounded by the planned requests. This is a call prefix, not complete Python
caller control or rollback after a failed second call.

## Remaining scope

Conditional aligned eight-byte CLIENT word/layout/storage and payload-lifetime
interfaces with stable values and primitive fresh return/retirement provenance.
Logical uninitialized or retired words are not physical malloc/free zeroing.
Native dictionary allocation and identity/address storage, object/type/refcount/
GC constructors, iterator creation and constructor interleavings, allocation/
exception/callback/value effects, allocator metadata/library, bytes/compiler/
installed ABI/vendor/source-binary/integer/hash/equality/type/machine and graph
copy/merge/clear/rollback remain open. Full implementation flags stay false.
The one existing narrow registry-separation flag is promoted; no paper or claim
status is promoted and no empirical/source-binary evidence is invented.

NEXT: owned empty receiver births and shared-registry insertion, then native
constructor/iterator histories in the SAME existing graph source order.

## Verification

Full unchanged guarded audit passed at 2026-10-07T02:25:31.890793+00:00 with 435 Lean sources and 4297 declaration roots. All 48 new roots use only accepted logical axioms; all 4249 preceding root axiom sets and prior Lean sources are preserved, except appended imports/audit roots with original byte prefixes intact. Current source/claim/paper hashes and the pinned compiler commit match. Only four cost rows gain proof roots/remaining text; all other 183 rows, top metadata and every row status are unchanged. All 24 protected inputs and other tracked paths outside the allowed proof/bookkeeping set are preserved. Inventory/ledgers agree; original checker and hard-quota guards pass. The only promoted existing runtime boolean is the narrow post-update registry-separation flag. Both paper flags and every full physical implementation flag remain false. Trusted Stop performs the immutable checkpoint audit after this turn.


Native graph payload birth/constructor batch: four modules register 40 roots. Primitive valid fresh object payload allocation precedes the SAME literal empty-set reset and registry insertion. Freshness derives absent old native/source object records, disjoint scratch/peer views, post-insertion separation, ALL old receiver fields/whole owners/readiness and new receiver readiness on ONE shared heap. Actual allocation and six reset events are exposed. State-dependent primitive allocation responses construct finite graph birth prefixes, with None stopping before reset/dictionary birth or another allocation; successful event order, attempt bounds, reference registration and arbitrary old owned word/view frames are derived. The pred dictionary comprehension now constructs its native receiver births in the supplied dictionary order, retains outgoing records/words and empty incoming keys on every birth outcome, and derives ALL incoming references after successful birth completion. Those SAME born fields/registry, rather than supplied completed receiver histories, construct the following ordered pred[y].add(x) native calls on the actual current heap. Normal complete constructor output derives key-in-pred[y] iff key is an enumerated source and y is in its original successor keys. Every represented outcome retains outgoing object records, native/source result binding and shared separation, with actual source event prefix and add-call count bounded by the original enumerated successor edges. Object payload allocation error and set-method allocation error remain distinct: the former has no failed birth source event and starts no adds; the latter retains its partial native add. Scope remains aligned eight-byte word CLIENT payload allocation/reset/call effects and graph dictionary/set API binding, not native object/type/refcount/GC allocator or dictionary implementation. Literal native iterator reads/interleaving/creation, dictionary allocation/errors, exception/callback/dynamic values, allocator metadata/library/byte/compiler/ABI/source-binary/type/integer/machine, copy/merge/clear/rollback/full runtime remain open. NEXT: bind literal set-next scans and native current outgoing word reads to these SAME born-registry constructor calls, derive stable outgoing heap fields/slots and exact lazy error prefixes/charges without final iterator/table certificates. All prior later-stage/backend/correctness/full corrected arithmetic/empirical obligations remain unfinished. No cost-row status or existing runtime/paper flag is promoted; the Goal stays active. See [NATIVE_GRAPH_BIRTH_REVIEW.md](NATIVE_GRAPH_BIRTH_REVIEW.md).
