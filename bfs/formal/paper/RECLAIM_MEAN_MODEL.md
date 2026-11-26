# Reclamation and collapse in the paper model

[Reclaimmean 11](RECLAIM_MEAN_ACCEPTED.json) checks seventeen new theorems
in a fresh 543-module / 2,924-declaration source/type/axiom/kernel audit on
Lean 4.35.0-rc3. The first algorithms and statements remain byte-identical;
the [six-attempt strategy review](RECLAIM_MEAN_STRATEGY_REVIEW.md) is retained.

This component targets the destructive part of cut/correction and the
mathematical reclamation needed by the paper's update bound. It reuses
existing certificate-node, cell-map, done-map and dictionary clients. It
introduces no field encoding or alternative storage implementation.

`PaperReclaimMean.clear` reads the actual node, follows the returned child
handles, passes each returned bank to the next call, then deletes the node
and its cell or completed-vertex mapping. The done bank is separate from
the certificate bank, as in the accepted reconstruction caller. The exact
`CertificateReclaim.clear` stores are conclusions, together with common
returned cursors, preservation of other certificate-bank key families,
closed node fields and nonincreasing logical dictionary sizes.

`PaperCollapseMean.collapse` saves the returned parent/birth header, runs
that reclamation, then writes the replacement cell at the same handle and
its fresh cell-map entry. The output is the exact source collapse, with
at most eight additional logical certificate records. The supported-subtree
result gives the replacement-root representation, outside-subtree heap
frame, completed-vertex erasure and a linear expected bound.

General theorems quantify over the actual caller's fuel. The supported
corollaries use structural depth as a proof witness for sufficient fuel;
they do not provide a free runtime depth computation. The existing
`StoredCutForest`/`CollapseView` source results derive sufficient fuel from
the maintained node counter for the collection caller. That caller and its
record-room propagation still require composition.

Expected costs use the same retained uniform affine-hash seed in all calls
and both banks. Existing dictionary/request laws justify costs; finite-sum
linearity adds correlated phase costs. Old numeric label, handle, field and
record-room premises remain explicit. No terminating execution, future
table family, traversal budget or desired total expected cost is a premise.
The supported subtree supplies the visit bound through the already proved
source reclamation theorem. Scalar recursion, branching and caller frames
are charged. The constants are conservative model units, not latency data.

Deletion preserves or reduces logical record counts and restoration adds
at most a constant number. This does not prove simultaneous peak model space
or global address bounds. Whole collection/drain/correction/resumption,
remaining active/history expectation, global domains/space, corrected
components, ordinary BFS and final S08 reconciliation remain open. Python,
interpreter, ABI, compiler, packaging and concrete allocation are excluded.
