# Complete map and identity clients within the static verifier

This is a necessary dependency of `LEX:prop:verify` and
`LEX:complexity:probability`, inside the existing S02.interfaces/S04.expectation
exit. It adds no major obligation. It concerns mathematical pseudocode on the
existing bounded-word record/dictionary model. Python, interpreter behavior,
ABI, compiler output, packaging and host allocation are outside its scope.

## Executed programs and conclusions

`PaperVerifierWriteScope` defines a syntactic write-region predicate over the
actual request constructors. Gets may read any key; puts/erases must target
the region; every possible reply continuation is checked. `meaning_frame`
proves logical lookup preservation outside that region through actual
execution. It does not assert an unchanged physical hash-table layout.
`PaperVerifierCountFrames` derives this predicate for the accepted count and
multiset programs. Distinct packed tag/owner regions are proved disjoint.
Consequently multiset scratch work preserves the expected/observed map keys;
this preservation is not a caller-provided postcondition.

`PaperVerifierMapInit.sweep` actually erases or sets each supplied key. It has
exactly `64*(length+1)` scalar words and `length` dictionary calls. Duplicate
keys are allowed. `PaperVerifierMapBasic.install` actually writes every row,
deriving the source last-write-wins map and the same exact meters. Missing
keys and present zero values remain distinct.

`PaperVerifierMapAgrees.agrees` performs both dictionary lookups for each
visited key and compares their optional values. It derives the source answer,
unchanged logical records, at most `192*length+64` words and `2*length` calls.
It may stop at the first disagreement.

`PaperVerifierMapCheck.check` is one composed program: charged key collection,
observed-key erasure, supplied-row installation, multiplicity-aware key-bag
comparison, and complete domain-value agreement. Its result is exactly
`PaperVerifierMaps.check`, including malformed/duplicate supplied rows. Its
complete charge is at most `1024*N` scalar words and `8*N` requests, where
`N = rows.length + domain.length + 1`. The expected-map representation on
the query domain is an **old-state input invariant**. The observed map is
derived from actual erase/install work on arbitrary old scratch contents.
Candidate population has not yet instantiated that expected-map invariant.

`PaperVerifierIdentityWord.check` uses the existing charged accumulator-based
node collection, actual scratch reset, count construction and count/nonzero
scan. It returns exactly `PaperVerifierCandidate.identity`; its true result
is equivalent to distinct, nonzero candidate IDs. It assumes bounded input
fields and node count, not a valid candidate, unique IDs or acceptance.
For `W = TreeCompare.weight (CandidateTree.forget h) + 1`, its complete
charge is at most `2048*W` scalar words and `8*W` requests.

Each recursion is structural on the program or supplied list/tree. The
finite request language executes every actual branch; no terminating-result
premise is used.

## Explicit computational model and probability boundary

Keys are the existing fixed-width packed tag/owner/index words: tags are
below 8, owners/indices below `2^bits`, and `2*bits+3 <= width`. Map payloads
are below `2^width`; count capacities follow from bounded list lengths.
These are local input-encoding conditions. Their global derivation through
the whole evolving graph history remains outside this component.

The complete map and identity programs use the accepted concrete dictionary
and retained affine seed. Their full means, including dictionary internal
work, are at most `2^22*N` and `2^22*W` times the finite seed sample count,
respectively. The theorems explicitly require the old dictionary model,
common initial cursor and enough record room for the derived call bound.
They invoke the proved request expectation law for the same composed program;
they do not substitute unit-cost dictionary calls for expected time. Scalar
units include the stated loop/control/list work and are conservative constants
in the existing word model, not measured host-language latency.

## Acceptance and remaining composition

The source-bound audit uses Lean 4.35.0-rc3, exact statement-type checks,
allowed-axiom checks and fresh imported kernel replay. The 43 new declarations
and algorithm definitions remain unchanged across proof-body repairs. Initial
and accepted input ZIPs preserve sources; intermediate attempts retain exact
source deltas. Failed remote object caches may be retired only after recovery.

The nullable encoding, actual expected-map population and complete cache
composition have since passed in `evidence/verifiercache_04`. See
[the cache card](VERIFIER_CACHE_CARD.md). The old-state expected-map invariant
of the local map theorem is now instantiated by actual candidate construction.
Next derive canonical-output fields and compose the SAME outer recorded
checker, reusing charged request-free conversions/recoveries.

The full recorded verifier, dynamic higher clients, global address/record
margins, simultaneous model-level space, corrected component accounting,
ordinary BFS and final reconciliation remain open. This component closes
no additional whole-paper claim and does not license whole-paper verification.
