# Actual certificate extraction in the paper model

Necessary dependency of `LEX:prop:verify`, `LEX:thm:complexity` and
`LEX:complexity:probability`, within S02.interfaces/S04.expectation.
This is mathematical costed pseudocode. It adds no Python, interpreter,
compiler, ABI, packaging or host-allocation completion requirement.

The selected program follows `PaperRecordingExtract`: read a certificate
node, distinguish a cell/done/branch, walk actual encoded member links for a
cell, and recurse on both branch children. Fuel controls the very same
recursion and rejection branches. Each node read executes the accepted seven
field requests. Member reads execute the accepted pointer requests.

`PaperExtractionWordDomain` derives the extra encoded-cell bound from the
source model. A present heap record is in the allocated footprint; the stored
shape puts its cell payload in the source slot set; that slot is below the
actual next-slot counter. The existing numeric invariant then bounds its
sentinel encoding. No assumed cheap extraction or correct output supplies
this step.

`PaperExtractionWordMembers` proves exact source output, unchanged records
and exact scalar/request meters for member walks, including all fuel and
failure cases. `PaperExtractionWordRead` proves exact source output and
unchanged records for node extraction. Its complete scalar work is at most
source scalar work plus 448 times source requests; its dictionary calls are
at most seven times source requests. This is operation substitution for the
same procedure, not a linearity assertion about malformed heaps.

`PaperExtractionWordCorrect.extract_correct` instantiates the existing
source shape/root/fuel extraction theorem. For an actual valid stored model,
the result is a tree equivalent to its source history, with at most
`524288*(nodes+vertices+1)` scalar words and
`8192*(nodes+vertices+1)` dictionary calls. Source invariants prove the
linear visits; the desired total cost is not a premise.

`extract_mean` applies the accepted concrete dynamic-dictionary law to this
same program, retaining one hidden seed. The complete finite-seed mean is at
most `4294967296*(nodes+vertices+1)` words. Its hypotheses expose the local
finite-word representation and record/request room, the source old-model
invariant, root safety and adequate fuels. These are local composition
conditions, not a proved global space or word-domain instantiation.

Composition with actual graph measurement, initialized word search and the
recorded verifier is still required. This component alone does not close
`LEX:prop:verify`, the expected update theorem or a whole-paper claim. The
remaining dynamic higher clients, global finite domains, simultaneous model
space, corrected component accounting, ordinary BFS and final reconciliation
keep their existing ledger exits. Existing lower-level proofs create no
additional requirements.
