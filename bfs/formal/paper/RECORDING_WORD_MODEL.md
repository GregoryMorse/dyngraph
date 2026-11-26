# Initialized named replay in the mathematical word model

Necessary dependencies of `LEX:prop:verify`, `LEX:thm:complexity` and
`LEX:complexity:probability`, within the existing
[recording card](RECORDING_WORD_CARD.md). This connects actual root-isolating
initialization, row seeding, focus, advancement, finite named replay and search.
Full certificate extraction/recorded-verifier word composition remains separate
until it is supplied. No whole-paper claim is closed by these dependencies.

## Observable source projection

The original source named replay maintains a `visited` field, but its subsequent
static certificate extraction reads only the partition and certificate stores.
`PaperRecordingWordSource.replay_base` identifies the exact base projection of
the actual source replay, including success and rejection. `extract_base`
proves extraction is independent of `visited` for equal base states.

The word search implements that projection. It does not materialize or query
the omitted visited map, and it supplies no cheap visited-query law. The source
initializer's additional done-map output is also unused by named search.
This is a stated observable refinement for the static recorder, not a claim
that all fields of a dynamic update have been represented. Dynamic clients
that observe visited/done fields retain their existing representation/cost exits.
The extraction/verifier composition must use this proved projection explicitly.

## Actual immutable adjacency access

`PaperRecordingWordGraph.Graph` is a read-only indexed adjacency-list input
in the standard record RAM model: a word-indexed head store, a local record
heap and a finite record bound. Each record stores a vertex, optional-next
flag and next index. Functional stores give RAM field-access semantics; no
function or entire list is treated as a word-valued dictionary payload.

The old input representation relates the actual head/record chain to each
logical row in its existing order, and bounds record indices and vertex words.
The executed row reader fetches a head and walks those records, constructing
the resulting list. The existing chain-walk theorem derives exact output and
work `64*(degree+1)+128`; dictionary records/cursor are unchanged. No row scan
is hidden inside a free `succ v` call. Row order is independent of hash layout.

This component starts from the represented immutable graph input. Its
construction from the general graph interface, global address/word choices
and simultaneous input/workspace storage remain S01/S04 obligations. They
are not assumed to have a desired linear construction or space bound here.
The input representation is distinct from the dynamic graph-update interface.

## Initialization and derived continuation invariants

Initialization starts with empty logical dictionary records and empty partition,
certificate and cell-map stores. It executes the actual root erase scan, writes
the root node and map, performs the actual optional root split, then seeds the
computed member/outer rows. The resulting base state is exactly the source
initializer. No correct initial machine, header, cache or next-state invariant
is supplied. Certificate and slot counters are derived to be at most 4 and 3.

Named focus reuses the actual checked owner/front guards and member edits,
with newly proved certificate/map frames. Returned cell bounds follow from
the old owner invariant. The executed adjacency reader then feeds the accepted
computed-group advancement. Source success/rejection, the new joint base
invariant and counter/slot growth follow from those executed procedures.

Finite named replay passes actual returned registers to the next iteration.
List induction derives termination, source-result projection and output
invariants. Counter/time/slot margins for the rest are derived from the executed
step's growth and the remaining row mass; no next invariant or terminating
continuation is a premise. A named order is a genuine source input, not an
assumed cheap request trace.

## Complete operation and expectation scope

For n supplied vertices, k order entries and actual neighbor-row mass m,
conservative complete allowances are:

| Procedure | Scalar words | Dictionary requests |
| --- | --- | --- |
| root header | 4,096 | 64 |
| root erase/header/seeding | `65536*(n+1)` | `8192*(n+1)` |
| one named advancement of degree d | `262144*(d+1)` | `1024*(d+1)` |
| finite named replay | `1048576*(k+m+1)` | `2048*(k+m+1)` |
| initialized named search | `2097152*(n+k+m+1)` | `16384*(n+k+m+1)` |

The same replay/search programs instantiate the retained-seed dictionary law.
Their complete unnormalized uniform word means are bounded by
`1073741824*(k+m+1)*samples width` and
`8589934592*(n+k+m+1)*samples width`. These loose proof allowances are not
benchmark measurements. Costs may correlate under one retained affine seed;
there is no resampling, independent-call-cost hypothesis or subtraction of
prefix upper bounds.

The explicit numeric domain includes `2*bits+4 <= width`, `7 < 2^bits`, bounded
input vertex codes and graph records, timestamp margins, and the displayed
counter/slot margins for the finite input. Search uses `2*(k+m)+8 < 2^bits`
and a cell-code bound for `m+4`. Its record/request margin is
`16384*(n+k+m+1) < 2^(width-2)` from empty contents. Those domains do not assert
an output invariant or total cost. Global instantiation remains open.

Full extraction/recorded-verifier word composition, dynamic higher callers,
global graph/word/address/record domains, simultaneous modeled space, corrected
component accounting, ordinary BFS S05-S07 and final S08 retain their exits.
Python/interpreter/compiler/ABI/packaging/host-allocation proofs are excluded.
