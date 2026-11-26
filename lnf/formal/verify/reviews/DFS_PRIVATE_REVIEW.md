# D3 ordinary private frame, stack and visited heap projection

Exact claim `red:inline:dfs_d3`, partial. Previous Goal turn: verified progress.
Starting trusted Stop `20261008T024036Z-59741ebe1d48` passed 699 sources / 6,091
roots; preservation baseline `134553121b617bdededb7fcdfda57b9ce31b3083`.

## Finite gap and acceptance

The record-control model previously had no concrete private dictionary, visited
set or frame-reference stack projection. This batch derives initial literal
frame/stack and empty visited views from actual fresh allocations, then derives
current private fields/buffers/stack and visited membership from source reads
and writes. Every updated representation is a conclusion on the produced heap.
Current before representations are ordinary inputs; no desired after stack,
correct path, final visits/adoption or unchanged whole after-state is supplied.

Acceptance: unchanged complete source ASTs; initial u/None/0/False dictionary,
actual stack last/field reads, literal idx read+1/store, flag and children stores,
fresh pending-frame push, actual last pop, visited.add(u), same-heap lower-frame
and buffer frames, exact Lean, original full audit/preservation/checkpoint.
Final focused SourceDfsPrivateMutations observed terminal exit 0 under exact
Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.

| Module | Public roots | Finite clause |
| --- | ---: | --- |
| SourceDfsPrivatePrimitives | 19 | String-key stores, membership insertion, last pop, constructed results and role/liveness frames |
| SourceDfsPrivateFrames | 24 | Actual four-field/frame/buffer and visited views, fresh initial allocations, key-write and visit membership effects |
| SourceDfsPrivateStack | 17 | Real reference arrays/top reads, unique frames, None distinction, initial stack, lower-frame-safe field updates and read+increment |
| SourceDfsPrivateMutations | 12 | Actual fresh push/pop, current HeapHybridState private projection, source top/u read then visit add, initial and interleaved transport |

All 72 public roots and four imports appended. D3 status/review remain partial.

## Source operations and representation

String maps use the existing Object.attributes map payload. The new primitives
perform plain string dictionary indexing/storing; this reuse does not convert
Python dictionary subscripting into attribute lookup. Private frame dictionaries
are tagged on fresh source allocation, so role separation protects same-shaped
Tree attribute objects. Existing key order is retained, new keys appended.
The source literal's four keys and initial values are exact.

PrivateFrameMemory binds actual u/children/idx/in_graph_search reads, current
object type/owner, and the referenced copied buffer with its actual encoded
contents. Pending None and initialized empty are distinct on the heap. Actual
key writes construct index, graph or children projections and frame other keys.
Current buffers are before-state objects read from actual copy/allocation; their
view comes from HeapChildCopyRun. Graph buffer construction remains separate.

Stack arrays hold REFERENCES in source bottom-first order; the logical slot
list reverses that order. arrayLastRead implements source stack[-1], including
its negative index, without using the older nonnegative read primitive. A
fresh literal frame followed by fresh stack-array allocation constructs the
initial one-frame/None-buffer projection. Current live roles and fresh heap
slots derive distinct addresses. Unique frame addresses are then maintained by
fresh push, with no supplied after uniqueness certificate. Actual frame writes
preserve every lower distinct dictionary and all buffers on the same heap.
Actual pop derives its returned last reference and current retained lower stack.

Visited storage is a membership enumeration. Existing members leave the set
payload unchanged; new members cons an enumeration entry. Label injection
proves exact membership even when the logical visited insertion trace repeats
a node. The active source never iterates visited; no physical/set iteration
order assertion is made. privateVisitTop reads stack[-1], then that frame's u,
then inserts the actual read node. It derives the visited update and preserves
current stack/frame/buffer views, instead of receiving a correct node/visit
family as an after-state certificate.

Fresh source roles frame=0, buffer=1, stack=2, visited=3 are unobservable logical
annotations. allocateOwned constructs them and derives old object/owner frames.
No runtime address equality assumptions, allocator/ABI/GC/GIL/compiler layer or
cost model is introduced. The existing normal Tree-write frames derive a
PrivateStorageFrame that transports actual private data to the produced heap.
This retains the BEFORE private control during a Tree call; it does not claim
that an unexecuted private push has already updated the heap merely because the
abstract Tree footprint changes its record control.

## Chronology and residual clauses

Outer visited=set() occurs before LCA/attachment and the inner initial stack.
The empty visited allocation is proved separately. Stack initialization starts
with the CURRENT empty visited view and transports it through the two later
fresh allocations. Earlier source Tree-call frame transport supplies the needed
current view; this batch does not reorder the actual visited allocation.

PrivateHybridMemory now binds stack references, all four frame fields, buffers
and visited membership to HeapHybridState. It deliberately does not bind the
clock projection. Whole pre/post/reverse/ts/ci representation, initial ci/ts
construction, lexical/local stack/visited/f/u/ts environment bindings and all
source iteration composition remain. The preceding explicit current scalar/
snapshot interfaces have not silently become outputs of every source run.
Graph successor/root-entry snapshot construction and interleaved timestamps/
window/copy/private operations must still project actual source iterations into
the prefix/protected Tree relations. Full instance/current-field-owner and
enclosing constructor/restore history remain explicit, along with normal suffix
adoption/non-adoption and full-field early-return integration. Complete method/
suffix termination, exception behavior, final configuration and costs retain
their exact other scopes.

NEXT finite D3 bridge: derive ci=[post[x],post[y]] and ts=ci[0] from actual source
reads/allocation; bind all current interval/reverse/time/window values; derive
matching scalar reads and private heap frames through timestamps and ci writes;
then compose the private operations with actual prefix and graph Tree calls and
graph/root snapshots. This is required for the exact non-adoption classification
before D3 promotion. Next whole claim snapshot_binding, then D1/D2 and repair/
caller correctness. Statuses may advance after whole scopes are reviewed.

source_dfs_private_binding.py --check passed unchanged COMPLETE graph/hybrid/
Tree/helper/constructor bindings and records exact source anchors and limits.
Focused errors/fixes plus the periodic failed WIP audit are retained in
DFS_PRIVATE_FAILURE_LOGS.json. The WIP audit caught new-module dependent-
elimination/parser/Nodup elaboration errors; corrected focused checks passed.
Original checker/resource guards were preserved. All prior proofs,
counterexamples, physical gaps and four false source-flag retractions remain.
Both papers incomplete; full persistent Goal active, reducible first.


Full unchanged audit observed terminal exit 0 at 2026-10-08T03:08:14.839463+00:00:
**703 sources / 6,163 roots**, exact Lean 4.35.0-rc3. All 72 new roots use
accepted logical axioms. Preservation passed against the turn-start commit:
all prior Lean bytes/root axiom sets and 45 protected inputs unchanged,
including eight earlier D3 binding scripts/manifests, papers, original checker/
resource controls, physical flags/retractions/counterexamples. Only D3 appends
progress roots/residuals; whole scope remains partial. Counts unchanged red55
/ irred110 unfinished; both paper flags false. All 187 queue rows refreshed
from audited ledger. NEXT finite D3 target: actual ci/ts construction and all
current clock/pre/post/reverse/time/window values, preserving private views
through literal timestamps/window writes; then whole source iteration and
normal suffix/non-adoption/early-return integration. Lexical/local and full
instance/current-owner/enclosing constructor/restore histories stay explicit.
No new physical layer. Goal active, reducible first. Immutable checkpoint follows.


Independent immutable checkpoint observed AFTER request terminal exit 0 and
actual local result.json read: `20261008T030948Z-77775492d81a`, commit
`77775492d81a346e4e5be4433e21419cc1ae3827`, checked 2026-10-08T03:09:57.561084+00:00;
**703 sources / 6,163 roots**, exact Lean 4.35.0-rc3. Every original checker
constraint passed; sources atomically committed. Claims SHA-256:
236b300bc566beef76382b96654e6b086b005192d8498a57f768a1dcf09d0074. Bundle SHA-256:
eca4d0000c16f7166108c44d57898c687a21348c2cd85f46a7abc431678a2268. Artifacts SHA-256:
35500cebccdcd891f4d25644228b0560be2a3fc42e9a89bd30fc351738f9e923.
Finite clauses closed: source private frame/stack/visited initialization and
current field/buffer views; actual idx-read+increment, flag/children stores,
fresh unique pending push, last pop and actual top/u-read then visited add.
No desired after-view/path/visit/adoption certificate. Whole D3 stays partial:
complete clock/ci/ts and lexical/local environment, graph/root snapshots and
whole source iteration projection/non-adoption/early-return integration remain.
NEXT finite D3 job: actual ci=[post[x],post[y]]/ts=ci[0] construction, whole
current clock-value representation and private frames through timestamps/ci
writes, then source composition. Current instance/owner/enclosing constructor/
restore histories stay explicit. Snapshot_binding then D1/D2 and repair/caller
follow. All earlier proofs/counterexamples/physical gaps/retractions/controls
retained. All 187 queue rows refreshed from audited ledger/checkpoint. Both
papers incomplete; persistent full-paper Goal active, reducible first.
Trusted Stop captures final documentation before the next substantive turn.
