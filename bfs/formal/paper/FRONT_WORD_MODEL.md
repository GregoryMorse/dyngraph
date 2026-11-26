# Actual front clients in the shared word dictionary

Necessary dependencies of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`; see
[the bounded card](FRONT_WORD_CARD.md). The source clients are precisely
`PaperRecordingFront.peek`, `pop` and `focus`, used by recording and replay.
The accepted member/outer dictionary programs are reused. This is a
mathematical pseudocode/word-cost model, not host-language verification.

## Numeric range comes from the procedure

An outer pointer fitting the word alone does not imply that its doubled
member-sentinel code fits the smaller address domain. `PaperCellWordRange`
therefore states the required structural range explicitly. Empty sentinel-0
initialization derives it. Actual pointer writes, unlink/insert/move/splice
preserve it, as do the computed split and append procedures with bounded
cell endpoints. This is a proved numeric invariant, not a supplied correct
next state, total cost or scan-multiplicity contract.

`PaperFrontWordRead.front_cell` derives the front cell's code bound from
that invariant. `peek_codes` derives both cell and vertex bounds of a
returned pair using actual peek and member-pointer closure. Pop does not
assume a bounded result in advance. Focus derives its target cell's bound
from the actual owner read and the proved owner-range invariant.

## Same reads, branches, answers and states

Peek reads the outer head. Head 0 returns none immediately; otherwise it
reads the member sentinel's next pointer and decodes the concrete parity
codec. A sentinel result returns none, a member result returns its actual
cell/vertex pair. The semantic theorem preserves logical dictionary
contents and gives the exact source answer and meters. The dictionary
cursor advances according to the actual one or two requests.

Pop follows that returned pair, erases the member, tests the resulting
cell and conditionally unlinks the outer cell. Focus reads the owner, then
the actual front when needed; its successful branch erases and prepends
the named vertex. Inactive branches and both post-pop empty branches are
included. The checked composition rules preserve actual replies, final
joint member/owner/outer representation, numeric closure, cell-pointer
range and exact source scalar/request work. They never substitute a cheap
procedure alongside a different correct one.

The request syntax, semantic record lists and meters are proof observations.
These clients execute finite pointer procedures, with no runtime history
log, dictionary enumeration or source-state oracle. Source-level validity
continues to follow from the existing semantic correctness chain and its
own stated preconditions; raw state refinement also covers inert/invalid
front branches rather than assuming them away.

## Complete means and remaining boundary

Derived allowances are at most 1,024 source scalar words and 32 dictionary
requests for pop/focus; peek uses 64 scalar words and at most two requests.
`PaperFrontWordCost` applies the proved dictionary law to the SAME programs.
Each has complete unnormalized uniform word mean at most
`16777216 * samples width`, hence constant expectation after division by the
positive sample count. This includes dispatch and dictionary internals.
It is an intentionally loose proof allowance, not a latency measurement.

Inputs are the represented old state family with common logical contents
and cursor under ONE retained uniform affine seed, numeric closure and the
derived cell-pointer range, `1 < 2^bits`, `2*bits+3 <= width`, a bounded named
vertex for focus, and `old_record_count+32 < 2^(width-2)`. Actual dictionary
layouts and costs may be correlated. The mean is unconditioned; clients
cannot inspect the hidden seed/layout or seed-dependent timing. Pop/focus
derive their final answers, state representation, word domains and ranges.
No per-call cost independence, seed resampling or desired-cost premise is used.

Remaining recording/certificate/search/tree/graph/registration/cache callers,
global finite-history word/record instantiation, simultaneous modeled space,
corrected component accounting, ordinary BFS S05-S07 and final S08 retain
their existing exits. No new whole-paper closure follows from this local
front-client dependency. Python/interpreter/compiler/ABI/packaging and host
allocation are outside scope.

Acceptance: [attempt 06](evidence/frontword_06/result.json), strict compilation, full exact types/allowed axioms and fresh imported-kernel replay of 502 source-bound modules / 2,745 declarations, including 33 new declarations. First/final code-only freezes and intermediate source recovery are preserved. The six exact whole-claim closures are unchanged.
