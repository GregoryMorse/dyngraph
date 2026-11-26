# Leaf preparation and reconstruction model

`PaperLeafFringeMean` composes two existing paper-pseudocode operations:
`PaperCutPreparation.leaves` and the accepted `PaperFringeMean.program`.
The runtime procedure queries the old owner index for each actual vertex;
an owned vertex queries its cell-to-certificate-node map, while an unowned
vertex queries the separate done bank. Missing leaves use the source's
existing zero fallback. The resulting pairs and returned certificate bank
feed fringe reconstruction directly.

The same retained uniform affine-hash seed is used throughout. Theorems
bound the unnormalized finite-seed sum, multiplied by the sample count;
they do not assume independence between successive phases. Existing
request/dictionary laws justify probe costs. Scalar caller and list work
is charged explicitly. This is the paper's standard computational model,
not Python syntax, interpreter behavior or concrete allocation.

Input premises describe the OLD supported/valid/exact certificate, machine
and done representations, initially empty fringe memo, common old cursors
and finite label/handle/cutoff/word/record-room domains. The procedure
derives the intermediate table family, leaf-pair values, their bounds and
length, unchanged logical dictionaries, returned source reconstruction,
machine representation and cleared memo. A next invariant, prepared leaf
list, traversal budget and total expected cost are not premises.

`locate_mean`, `leaves_mean` and `reconstruct_mean` establish, respectively,
constant expected preparation per vertex, the actual linear preparation
loop and its composition with the event-sensitive fringe procedure.
Constants are conservative model units, not latency measurements.

This closes the prepared-leaf caller gap of the fringe component. The
whole dynamic update expectation, global numeric domains, simultaneous
space, corrected component interfaces, ordinary BFS and final manuscript/
kernel reconciliation remain separate existing obligations. No new
host-language or backend refinement completion requirement is introduced.
