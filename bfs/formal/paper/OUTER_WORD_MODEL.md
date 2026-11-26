# Actual split and append in the shared word dictionary

Necessary dependencies of `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:prop:verify`, with the local exits in
[the card](OUTER_WORD_CARD.md). This is mathematical pseudocode and expected
word work; it introduces no host-language verification requirement.

`PaperOuterWordModel.Rep` jointly represents actual
`IndexedRefinement.State Nat`: member links and owners use the accepted
member representation, and outer next/previous pointers use row 0 with
sentinel-0 defaults. Both live in the SAME dictionary. Empty initialization
derives the representation and numeric closure. Word domains follow from
closure and explicit numeric bounds. `outer_of_keeps` and `members_frame`
prove both directions of field preservation, so sequential composition
does not assume an already represented next state.

`PaperOuterWordProgram.split` first executes the actual transfer to the
fresh cell, then the actual empty test on the source. The returned Boolean
controls the outer splice, including whether the old source is removed.
`appendCell` executes actual seeding followed by outer insertion before
sentinel 0. Their correctness theorems derive precisely the existing
`PaperRecordingCells.split` / `appendCell` states and scalar/request meters,
together with the final joint representation and numeric closure. The input
lists are the source algorithm's lists; semantic observations add no runtime
history. Termination follows from the checked finite member loops and finite
pointer procedures, rather than a terminating-call premise.

For input length k, each source procedure has derived allowances of at most
`320*k+384` scalar words and `11*k+10` requests. The cost theorems apply the
proved dictionary law to the SAME composed programs, deriving complete
unnormalized uniform mean at most `8388608*(k+1)*samples width`. Dividing by
the positive sample count gives O(k+1) expected word work. Request dispatch
and dictionary internals are paid; the bound is not a unit-dictionary count,
latency measurement or independence-of-call-cost assumption.

The numeric domain is `2*bits+3 <= width`, `1 < 2^bits`, bounded member and
cell codes, and `old_record_count+11*k+10 < 2^(width-2)`. Initial dictionary
states represent common logical contents/cursor for the retained uniform
affine seed. Actual layouts and costs may be correlated. These are
unconditioned means, with no resampling or access to hidden layout/timing.
The final representation, closure, word domains and operation allowances are
proved; no desired output, trace, total-cost or scan-multiplicity contract
is used. Freshness and list-validity preconditions of the existing semantic
algorithm remain relevant to higher correctness theorems; raw pointer-state
refinement itself handles aliases and the source's actual overwrite order.

Remaining: instantiate higher recording/search/tree/graph/registration/cache
callers and the full initialized/static-verifier expected bounds, global
finite-history word/record margins, simultaneous model storage, corrected
component accounting, ordinary BFS S05-S07 and final S08. Local split/append
does not establish any of those by itself. Eight rounds, 17 obligations and
six whole-claim closures are unchanged.

Acceptance: [attempt 05](evidence/outerword_05/result.json), strict compilation, full exact types/allowed axioms and fresh imported-kernel replay of 496 source-bound modules / 2,712 declarations, including 13 new declarations. The six exact whole-claim closures are unchanged.
