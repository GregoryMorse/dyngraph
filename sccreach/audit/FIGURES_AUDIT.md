# Figures 2-4 and Appendix A (R06)

Evidence level: audit. Tools: `ref/figures_audit.py` (runs the released generator `sccreach.paper_inc_dec_scc` from a
temporary copy and diffs its DOT output against `source/journal_tex/*.dot` and the published PDF text; result in
`evidence/R06/figures_diff.json`), `ref/test_model.py` (recomputes Figures 2 and 3 with the reference model), and the
rendered published page 103 (`evidence/R06/page-16.png`, PDF page 16).

## Figure elements

| Element | Check | Result |
|---|---|---|
| Fig. 2 digraph (14 edges) | generator output; model initial state | identical (`graph_edges` diff empty); the 14 edges are `APPENDIX_A_EDGES` of the model |
| Fig. 2 SCC DAG and all 7 labels | generator; model `State(...).canonical()`; PDF text | identical; labels also occur in the PDF text |
| Fig. 3 digraph | generator; Fig. 2 + edge (5,3) | the generator prints 14 + 1 = 15 edges; the TeX source and the published page 103 draw 14: **edge 1->3 is missing** (E14) |
| Fig. 3 SCC DAG (6 nodes, 6 edges) and 6 labels | generator (which prints `r1->r7` twice, deduplicated by dot); model after Alg. 1 | identical |
| Fig. 4 sub-graph (nodes 3,4,5,6,7; 7 edges) | induced sub-graph after the removal (model Nuutila oracle) | correct; the generator prints the whole graph here, so the figure was cut down by hand |
| Fig. 4 SCC DAG and labels | generator vs paper | same components and reach sets; the paper labels {5,6,7} with root 5, the generator with root 7 (Nuutila's root); harmless since roots are arbitrary (INT-6), but not reproducible from the code |

## Appendix A sentences (p. 102)

| # | Sentence (abridged) | Classification |
|---|---|---|
| 1 | "When the edge (5,3) is added, it creates a new SCC" | correct (model, Fig. 3) |
| 2 | "the component represented by 4 traverses to component 7 which is the source node component" | correct (comp. of 3 has root 4; the comp. of 5 has root 7) |
| 3 | "components 8, 9 and 10 are ignored since they do not reach component 4" | true but not the test of line 9, which asks whether `v` reaches `x_c` = component 7 (E15) |
| 4 | "the two components are collapsed ... reachability merged by a union operation" | correct (Alg. 1 lines 10-12; new root 7, matching Fig. 3) |
| 5 | "the reachability for the predecessors of the new component is propagated backwards" | correct (components 1 and 2 gain 3, 4, 9) |
| 6 | "Nuutila's algorithm computes the SCCs for the sub-graph ... as shown in Fig. 4" | correct up to the root label |
| 7 | "components 8, 9 and 10 are not in the sub-graph so ... all of them are included in the new reachability sets" | describes the released code (every new component starts from the old external reach, `rs`), not Algorithm 2 line 16; and "all of them" is not the final state: component 9 is reachable from {3,4} only (E12, E15) |
| 8 | "the SCCs which reach the target as well as all SCCs the target reaches is computed in a single topological ordered predecessor-based traversal" | describes the code's `visited`/`reachFrom` pass; not in Algorithm 2 (E12) |
| 9 | "predecessor-based propagation starts from the new SCCs" | describes the code (`allpreds` is seeded with the new components); with the printed line 23 this is wrong (E03: reproduced on this very instance) |

Final state after the deletion equals Figure 2 up to root names (model test), so the example itself is consistent;
what is inconsistent is the narrative with the printed Algorithm 2.
