# Paper model: initialized growing LexBFS pseudocode

The [current completion boundary](MATHEMATICAL_COMPLETION_BOUNDARY.md) governs
future proof detail. The model is costed mathematical pseudocode with justified
standard primitives. Existing concrete dictionary/word/native proofs below
are reusable instances, not a requirement to lower every remaining caller.
Complete algorithmic accounting, the expected-cost lift and model-level space
remain required; none is supplied by this scope clarification.

Current verifier endpoint: `partitionoutput_02` closes `LEX:prop:verify` under
the explicit word/dictionary model, with the complete expected bound,
recoveries and actual intermediate-partition output witness. See
[the current queue](../../PROOF_ROUND_QUEUE.md) and
[remaining dynamic/space packets](DYNAMIC_EXPECTATION_EXIT.md).
The component discussions below retain their original scope and evidence.

This project now proves initialized growing LexBFS correctness and supplies
ingredients for `S01.model`, `S03.cost` and `S04.space`. Its claim anchors are `LEX:thm:correct`,
`LEX:thm:complexity`, `LEX:lem:events` and `LEX:lem:size`. It does not replace
the separate corrected ordinary-BFS pseudocode obligations.

## Selected definitions and entry conditions

`PaperLexCore.State` and `PaperLexCore.Model` select the existing
`CircularLevelCore` state and its joint invariant. Its components describe the
selected order and both indices, recorded certificate and leaf/rest indices,
reachable BFS parent/level fields, indexed circular child lists and the level
boundary array. Reference trees in the invariant are mathematical witnesses.

`PaperLexCore.create` is exactly `CircularLevelCore.create`.
`PaperLexCore.update` is exactly `CircularRawUpdate.update`, with the certificate
support witness derived from the old joint invariant. These wrappers do not
choose a different suffix or substitute a scanning reference.

The update entry is a valid finite registered state with old order
`pre ++ pivot :: post`, root in the duplicate-free vertex universe, edited head
registered and outside `pre ++ [pivot]`, and the old arc value opposite the
requested new value. Successor/predecessor lists describe the new graph;
successor lists have no duplicates. The new graph is closed on the registered
universe. These are old-state/input conditions, not assumed conclusions about
the updated state, termination or cost. A self-loop cannot satisfy the entry
conditions. `PaperFrontend.dispatch` now adds all registered inert entries and
uses this exact active branch. Its cached tests derive either exact inert
history/model preservation or the active entry conditions. There is no runtime
scan of the ghost old order. The growing composition below now supplies the
new-endpoint and arbitrary finite-history cases.

## State/result correspondence and termination

The actual definition calls `CircularBucketUpdate.update`, with actual
`BoundaryTrim.trim` and `BoundaryResume.run` around it. The dependency chain
contains the stored fringe discovery, cut/group collection, four-case boundary
correction and stored continuation. The new state and charge belong to that
same call. No forest height invariant, desired intermediate state or correct
suffix is supplied by the caller. `model_supported` derives the stored-support
witness needed for the ancestor walk from the maintained certificate invariant.

The imported definitions are total Lean programs, without partial/admitted
definitions. Their stored continuation uses the registered-size fuel internally.
The correctness theorem proves a complete rooted order and joint final
invariant for this entry, so fuel exhaustion is not assumed to produce the
desired result. `PaperRegisteredSequence` now derives existence, uniqueness and
correctness of every finite actual dispatcher execution on a fixed registered
universe, starting from the computed initializer. Each next joint invariant
and graph closure is derived. The later `PaperGrowingSequence` now extends
this to actual indexed registration and arbitrary growing actions, as below.

`PaperGraphSupport` expresses finite graph well-formedness: every arc endpoint
is tracked. It derives fresh isolation and successive graph support.
`PaperEndpointRegistration` characterizes the actual stored leaf-index lookup,
then composes both insertion endpoints without a ghost-universe scan.
`PaperCachedFrontend.active_eq` identifies its active procedure with the SAME
checked cache repair; inert branches retain the physical cache.

`PaperGrowingSequence` composes computed initialization with arbitrary finite
standalone-registration/insertion/deletion actions. It proves actual execution
existence, uniqueness and correctness of every execution, deriving the full
final graph/certificate/order/tree/level/boundary/cache model and enlarged
universe invariants. Ghost order and universe arguments do not change its
computed result. This closes `LEX:thm:correct` and `LEX:extra:mixed_sequences`.
[The growing-history model](GROWING_HISTORY_MODEL.md) maps each paper correctness
clause to the exact final-model fields. Full time/space and the separate
mathematical verifier/projection/component interfaces remain open.

## Cost units and the normalization theorem

The `charge` field is the existing compositional **selected charge**: a natural
number propagated through the actual procedure. It is not elapsed time, a
Python step count or a complete word-RAM count. In particular, establishing
complete coverage of operation costs belongs to `S03`, and the expected-time
lift belongs to `S04.expectation`.

The selected graph layer models indexed map/list/array access through abstract
stored fields. Function-valued maps are extensional specifications of those
fields. A concrete evaluation of an accumulated chain of functional closures
is not being charged as a constant-time dictionary implementation. The required
`S03` refinement must justify each used access/assignment as an operation of
the explicit data-structure model and pay for every traversal or copy.

For `U = remaining V (pre ++ [pivot])`, the earlier composed selected-charge
bound contains old outgoing degrees as well as new successor/predecessor
lengths. `PaperDegrees` proves that every vertex in `U` differs from `pivot`,
so all of its outgoing arcs are unchanged by the edit. Duplicate-free `V`
therefore bounds the old outgoing-degree sum by the actual new successor-list
mass. No assumed scan multiplicity or total complexity bound is used.

The paper-facing conclusions checked in `current_evidence.json` are:

- Initialization preserves the joint invariant and has selected charge at most
  `432 * (1 + |V| + D_out(V) + D_in(V))`.
- The registered non-inert update preserves that invariant, produces a
  root-first, duplicate-free replay-valid order covering exactly the new reachable set,
  bounds the resulting certificate allocation
  by `2 * (|V| + m_new) + 3`, and reports exactly the newly unvisited old suffix
  vertices in reverse order.
- The same result has selected charge at most
  `1024 * (1 + |U| + D_out(U) + D_in(U))`. The entry conditions themselves imply
  `|U| > 0`, giving at most `2048 * (|U| + D_out(U) + D_in(U))`.

Here `D_out` and `D_in` are sums of the supplied adjacency-list lengths. For
the paper's finite-graph adjacency representation, these are the corresponding
degrees. Any finite-universe/adjacency law needed for that identification must
be stated; arbitrary list-producing functions do not receive a runtime bound.

## Computational-model boundary still to discharge

The registration dependencies in [REGISTRATION_MODEL.md](REGISTRATION_MODEL.md)
now derive the enlarged-universe canonical history and final miss-cell
property, including the singleton-root split and a two-node growth bound.
The actual member-link insertion/owner assignment has a representation/frame
proof, and its fresh owner key follows from the old joint model. The recursive
right-spine history edit is a ghost specification; it receives no runtime
credit. [The stored registration](STORED_REGISTRATION_MODEL.md) now composes
the actual member/outer links, root event, cell/done maps and registered count
and derives the full enlarged-universe joint model in both cases, under the
explicit old `Cache` invariant. The actual initializer now supplies it through
[CACHE_INITIALIZATION_MODEL.md](CACHE_INITIALIZATION_MODEL.md), with a derived
linear right-child read bound and a verified local zero-slot normalization.
Initialized isolated registration blocks are composed without an external
cache hypothesis. The active repair below now maintains it; growing mixed arc
histories remain open. These selected charges do not close the complete time bound.

[PaperResumeFrame](PaperResumeFrame.lean) now derives earlier-branch record
preservation through the SAME complete `CircularRawUpdate`, including actual
cut, all four boundary cases and forward continuation. Every old branch with
event time `<T` retains its full node data and child addresses. The proof
uses old representations and derived intermediate correctness; the desired
frame is a conclusion, never a caller contract. See
[the precise frame model](PREFIX_FRAME_MODEL.md). These are mathematical
handles and pseudocode records, not ABI addresses.

[PaperCachedRepair](PaperCachedRepair.lean) now composes the actual saved-parent
walk, SAME active update, new-heap right descent and checked normalization.
Common-prefix replay and the actual frame derive retained rightmost-path
placement and its suffix height. The resulting full cached graph model and
combined read bound `2*s+4` close `LEX:extra:cache`. Its selected charge is at
most `4096*(s+D_out,new+D_in,new)`; this is not full RAM or expected time.
[The repair model](CACHE_REPAIR_MODEL.md) states the input graph laws, computed
fuel, actual counters and remaining growing-history/cost/space obligations.

[PaperFrontend](PaperFrontend.lean) has a complete local guard allowance of
64 scalar/control words, one arc-status query and at most two position queries.
`model_positions_bounded` derives positive cached ranks at most `|V|` from the
old invariant. The edited graph and dictionary-internal operations are separate
model operations. [The frontend model](FRONTEND_MODEL.md) records the registered
case split, exact replay/model transport and initialized sequence theorem.

The intended standard model has bounded-word scalar operations and field
accesses, linked-list handles, and an explicit randomized-dictionary ADT.
The closed pointer fragment is now interpreted in
[PaperPointerModel](PaperPointerModel.lean) and
[PaperPointerOps](PaperPointerOps.lean), with exact store/field-count refinement
and full local word budgets of 25/75/109 for clear/append/erase. Its
[model note](POINTER_MODEL.md) states the atomic-pointer and bounded-handle
interpretation, scalar/control costs and local frame laws.

[PaperRankOps](PaperRankOps.lean) and [PaperRankGraph](PaperRankGraph.lean)
now add bounded rank-array suffix loops with exact store/selected-charge
refinement, scalar/control/array word accounting and finite offset/cursor
bounds. The actual composed graph update instantiates the array capacity
conditions from its maintained old and computed new rooted orders; its
rank replacement has word allowance at most `28*s+24`. This does not count the
other graph operations or make array allocation/initialization free.

[PaperPositionOps](PaperPositionOps.lean) and
[PaperPositionGraph](PaperPositionGraph.lean) add the actual deferred
write-then-clear position procedure. Exact store/selected-charge refinement
and computed deletion-stream bounds give at most `28*s+24` scalar/control words
and `2*s` separate dictionary requests. Intermediate written positions and
final cleared positions have positive ranks at most `|V|`; explicit word room
then bounds their values. Dictionary-internal time is not included in that
scalar count and remains a separate expectation obligation.

The global word/address convention, remaining graph primitives and full
operation composition, all covered scratch and modeled allocation/reclamation
costs, exact dictionary probability/client laws and covered simultaneous
workspace are outstanding mathematical dependencies.
None is replaced here by a desired total-cost or total-space hypothesis.

Thus these results do not close `S01.model`, `S03` or `S04` by themselves. They
pin the composed semantic definition and eliminate a genuine degree-accounting
gap at the selected-charge layer. They prove nothing about Python, an ABI,
compiler output, interpreter behavior or concrete runtime allocation.

## Source migration and evidence

[Complete canonical recording](RECORDING_MODEL.md) now includes actual graph
measurement, initialization, named grouped replay and heap/member extraction
in the same full verifier client bound. Exact acceptance and recoveries are
composed with that procedure. Dictionary internal expected time, remaining
dynamic operation costs and covered model workspace remain explicit open
dependencies. The static O(n+m) recorder is not substituted into the dynamic
updater and assigned a suffix-sensitive bound.

[The verifier cost model](VERIFIER_MODEL.md) supplies the surrounding word
operations and dictionary requests, with exact acceptance and complete
order/fringe/slice recovery composition. Order/fringe dictionary requests are
proved zero. [The complete recording model](RECORDING_MODEL.md) now includes
actual initialization, named replay/grouping and heap extraction in the same
full verifier client bound. Dictionary expectation remains open. These client
counts do not close the expected verifier-time or dynamic runtime claim.

[The suffix client model](SUFFIX_CLIENT_MODEL.md) checks the actual resumed
leaf continuation, predecessor tests, leaf-index maintenance, node/index
reclamation and cut preparation. Exact result equivalence and universal
operation normalization permit reusing the existing graph/representation
bounds. This does not cost a scanning ghost reference as an efficient update.
[The stored composition model](STORED_COMPOSITION_MODEL.md) now connects the
actual memoized fringe and four-case boundary/seeding clients to that SAME
resumed search, deriving correctness, certificate size and a suffix/new-degree
client bound. Its direct boundary corollary matches `LEX:lem:correction`.
Outer growing-update operation composition, dictionary expectation, the global
word/address convention and covered model space remain open. No Python/
interpreter/compiler/ABI/host-allocation gate is added.

[The interface model](INTERFACE_MODEL.md) now gives the actual implicit slice
projection a complete fixed-field record-operation allowance and proves exact
output equivalence. It also closes undirected component concatenation. The
candidate verifier retains the manuscript's supplied-valid-order hypothesis;
independent order recognition is not a completion gate. Its full RAM cost
remains open. The former optional component-rebuilding suffix budget is
refuted by a checked path family, and the ignored manuscript now charges
discovery/registry/rebuilding separately. The corrected accounting remains
open. These interface results do not make the full dynamic cost theorem true
by assumption.

`prepare_sources.py` records each original source hash and its migrated hash.
The `deps/` copies add a module header, public imports and an exposed public
section; the original mathematical declaration bodies are retained. Original
legacy source bytes and frozen receipts stay unchanged. Migration earns no
credit before the relevant dependency closure is freshly compiled,
its theorem types and axioms checked, and its imports replayed by the kernel.
The retained new source copies are the active mathematical project, not a set
of historical failed-run archives. Only reports and exact small audit-driver
versions are retrieved from `.111`; the mathematical sources are local.
The first and accepted source ZIPs are the two small, code-only input freezes;
intermediate failed attempts retain diagnostics and the changed new source text,
not repeated complete dependency/object/result archives. No build cache is
downloaded to this computer.

## Current S04 dictionary probability dependency

The [concrete dictionary model](HASH_MEAN_MODEL.md) now has strict
source/type/axiom/fresh-kernel acceptance in
[hashmean attempt 04](evidence/hashmean_04/result.json). It derives
the odd multiply-shift collision law and complete means for actual
separate-chaining requests and a history retaining one uniform seed.
Actual head clearing is included in the initialization/history bound.
The fixed-capacity numerical load domain and seed-independent logical
request stream are explicit. Dynamic load/rebuilding, full-paper encoded
request instantiation, global finite words/addresses and modeled peak
space remain open. This is an S04 dependency, not the entire expected
update-time theorem; no Python or host-runtime proof is required.

## Accepted local resize dependency, 2026-11-14

[The local model](LINEAR_RESIZE_MODEL.md) has strict source/type/axiom/
fresh-kernel acceptance in [attempt 03](evidence/linearrows_03/result.json).
The affine family has proved pair and fixed-bucket laws. Actual one-bucket
split/merge preserves row contents and has a complete expected local word
charge; numeric capacity/load and local head/chain bounds are derived.
Use [LINEAR_DICTIONARY_CARD.md](LINEAR_DICTIONARY_CARD.md) to compose
actual get/put/erase, deriving the changed counter and rows,
then the retained-seed history and full paper request lift. Whole-algorithm
space and global words/addresses remain open. Do not reopen cursor routing
or probability arithmetic or add host-runtime proof requirements.

## Accepted actual dynamic dictionary law, 2026-11-14

[The dictionary model](LINEAR_DICTIONARY_MODEL.md) has strict source/type/
axiom/fresh-kernel acceptance in [attempt 04](evidence/dictionary_04/result.json).
Actual probes derive changed counts and post-request rows; the SAME local
resizer derives the new represented state and load. The complete request
mean is at most 65536 words. Actual initialized tail-iterative histories
retain one affine seed pair and have mean at most 262144*(requests+1) on
the explicit numeric finite-word domain, with no runtime history log.
Use [PAPER_REQUEST_LIFT_CARD.md](PAPER_REQUEST_LIFT_CARD.md) for the SAME
full LexBFS/verifier encoded requests and exact per-update expectations.
Global word/address instantiation and whole-algorithm modeled space remain
open. No host-runtime or backend proof is required.


The finite child-client/segment dependency is now accepted in
[wordclients attempt 06](evidence/wordclients_06/result.json):
473 source-bound modules / 2,607 declarations,
including 30 declarations in six new modules.
The SAME concrete read/write and empty-owner programs refine the source
child surface and satisfy its request allowances with full word means.
The retained-seed segment starts from the actual initialized prior state;
a numeric count/request margin derives its word-safety conditions.
See [the exact local model](WORD_CLIENT_MODEL.md). Full higher callers,
global finite words/addresses and simultaneous model space remain open.
No new whole-paper claim is closed by these dependencies.

The reply-driven composition and actual deferred-position stage are now
accepted in [requestcomposition attempt 04](evidence/requestcomposition_04/result.json):
479 source-bound modules / 2,624 declarations,
including 17 new declarations. The SAME client follows executed replies,
derives its final semantics and has a retained-seed full word mean. Its
position instance has exact source scalar/request meters, other-field frames
and the actual graph-update position field with O(s+1) expected word work
on the explicit numeric word domain. See [the exact model](REQUEST_COMPOSITION_MODEL.md).
Other callers, global word/address margins and whole-algorithm space remain
open. Reuse these results; no Python/compiler/ABI proof is a completion gate.

The shared indexed-list word clients are now accepted in
[indexedword attempt 06](evidence/indexedword_06/result.json):
485 source-bound modules / 2,659 declarations,
including 35 new declarations. Actual unlink, insert, move and splice
derive exact source heaps/meters, numeric pointer closure and complete
retained-seed expected word bounds. Canonical defaults match self-link or
sentinel initialization; a concrete bounded parity codec covers the actual
sum-address member heap. See [the exact model](INDEXED_WORD_MODEL.md).
Reuse these primitives and sequencing for owner guards and higher callers;
global word/space instantiation and the full-paper expectation remain open.

The actual guarded member clients are now accepted in
[memberword attempt 03](evidence/memberword_03/result.json):
493 source-bound modules / 2,699 declarations, including 40 new declarations.
The SAME dictionary holds member links and owners with proved disjoint frames.
Actual move/erase/insert/prepend guards, the empty test and finite transfer/
seeding loops derive exact source states/meters, numeric closure and complete
retained-seed expected word bounds. Outer-list fields are preserved.
See [the exact model](MEMBER_WORD_MODEL.md). Reuse these results for actual
outer split/append, then remaining higher callers, global numeric margins
and simultaneous model storage. Full-paper expected time and the six exact
whole-claim closures are unchanged; no host-runtime proof gate is added.

Actual outer split/append is now checked in
[outerword 05](evidence/outerword_05/result.json): 496 modules / 2,712 declarations,
including 13 new declarations. Transfer/seeding, the returned empty-test
branch and outer splice/insertion compose in the SAME member/outer word
dictionary, deriving exact source states/meters, numeric closure and complete
linear retained-seed means. See [the model](OUTER_WORD_MODEL.md). Reuse these
results for remaining recording/search/tree/graph/registration/cache callers,
then global word/record margins and simultaneous model storage. Those remain
existing paper exits; full-paper expected time and whole-paper verification
remain open. No host-runtime verification gate is added.

The actual front clients are accepted in [frontword 06](evidence/frontword_06/result.json):
502 modules / 2,745 checked declarations, including 33 new declarations.
Actual peek/pop/named-focus derive source answers/states/meters and complete
retained-seed constant word means in the SAME shared dictionary. The cell
pointer range is derived from empty initialization and preserved by actual
edits/split/append; returned cell/vertex code bounds are derived. See
[the exact model](FRONT_WORD_MODEL.md). Remaining recording/certificate/
search/tree/graph/registration/cache callers, global word/record margins and
simultaneous modeled space retain their existing exits. No whole-paper or
full expected-time closure and no host-runtime proof gate is added.

Actual certificate records and cell maps are accepted in
[certificateword 04](evidence/certificateword_04/result.json): 504 modules / 2,791 checked declarations,
including 46 new declarations. Seven actual field requests implement each
node access. Source-order fork/replacement/certificate-pop and cell-map
read/write/hit/pop derive exact source results, numeric closure, complete
meters and retained-seed constant word means. Node/map/partition frames are
proved in the SAME dictionary. See [the model](CERTIFICATE_WORD_MODEL.md).
Compose actual machine pop/split and remaining higher callers next; global
word/record margins, simultaneous modeled space and other paper exits stay
open. No full-paper expectation or host-runtime proof gate is added.


Actual machine pop, split and the finite grouped loop are now accepted in
[machineword 04](evidence/machineword_04/result.json): 507 source-bound modules /
2,821 checked declarations, including 30 new declarations. Actual semantic
partition paths preserve tag-7 fields. The SAME dictionary jointly represents
partition, certificate and cell map, with scalar registers. Executed clients
derive exact source states/registers, numeric closure and full meter
normalization. Finite iteration derives termination, counter/slot growth and
complete word/request volume linear in group count plus actual hit mass.
The SAME composed steps/loop have retained-seed constant/linear word means.
See [the model](MACHINE_WORD_MODEL.md). Next instantiate actual grouping and
advancing refinement under [the existing request-lift exit](GROUPING_WORD_CARD.md),
then remaining recording/replay/higher callers. Global numeric domains,
simultaneous modeled space and other paper exits remain open. The six exact
whole-claim closures are unchanged. No host-runtime proof gate is added.


Computed grouping, refinement and advancement are accepted in
[groupingjoin 02](evidence/groupingjoin_02/result.json): 514 source-bound modules / 2,855 declarations,
including 34 new declarations. Actual owner collection derives bounded pairs.
Stable grouping uses word head indices and constructed local records, paying
touched-head resets, exact bucket traversal and per-record release. The SAME
computed groups feed the checked machine loop, and actual pop composes with
that refinement. Source outputs/registers, joint invariants, termination and
complete linear operation bounds are derived; the SAME programs have retained-
seed full word means. See [the model](GROUPING_WORD_MODEL.md). The original
six-attempt batch stopped without acceptance; its documented strategy review
introduced three explicit source-equation interfaces, preserving every original
algorithm and 31 theorem statements. Next use [recording/replay](RECORDING_WORD_CARD.md)
within the same four request-lift exits. Global numeric domains, simultaneous
modeled space and other paper exits remain open. Six whole-claim closures are
unchanged; no host-runtime proof gate is added.


Initialized named recording/search is accepted in
[recordingword 05](evidence/recordingword_05/result.json): 522 source-bound modules / 2,891 declarations,
including 36 new declarations. Actual root erase, header and row seeding
derive the initializer base from empty stores. Immutable word-RAM adjacency
head/record traversal is explicitly charged. Actual focus and advancement
derive source rejection/success and register growth; finite replay/search
derive source base output, invariants, termination and complete linear volume.
The SAME programs have retained-seed full word means. Source replay's base
projection and extraction's independence of visited are proved explicitly;
no dynamic visited-query law is asserted. See [the model](RECORDING_WORD_MODEL.md).
Next compose [extraction and the recorded verifier](EXTRACTION_WORD_CARD.md).
Global graph/word/address/record and simultaneous space instantiation, dynamic
higher clients and other paper exits remain open. The six exact whole-claim
closures are unchanged; supporting proofs add no completion requirement.
