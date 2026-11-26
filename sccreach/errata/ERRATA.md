# Errata ledger (generated)

Generated from `errata/errata.json`; do not edit by hand. Paper: G. Morse, T. Kozsik, Fully dynamic strong connectivity and reachability in digraphs, Annales Mathematicae et Informaticae 63 (2026) 88-106, doi:10.33039/ami.2026.06.002.

| ID | Severity | Status | p. | Title | Rounds |
|---|---|---|---|---|---|
| E01 | major | confirmed-lean | 95 | Algorithm 2, line 13 chooses from the empty set P | R03, R24 |
| E02 | major | confirmed-lean | 95 | Algorithm 2 never propagates reachability after splitting an SCC | R03, R24, R29, R39 |
| E03 | major | confirmed-lean | 102 | Seeding the propagation with the new sub-components (as the Appendix A prose suggests) is also wrong | R03, R24 |
| E04 | major | confirmed-lean | 94 | Visited test compares a vertex with a set of roots; roots are revisited exponentially often | R03, R05, R22, R35 |
| E05 | major | confirmed-lean | 96 | The deletion bound O(m+n^2) does not hold for Algorithm 2 as specified | R05, R36, R37, X06 |
| E06 | moderate | confirmed-audit | 95 | The selection rules of Algorithm 2 do not match the analysed DFS order | R18, R36 |
| E07 | moderate | confirmed-lean | 92 | Union-find: the O(alpha(n)) justification is wrong; O(1) queries rest on a depth-2 invariant that the printed algorithm has and the released code lacks | R05, R07, R31, R33, X05 |
| E08 | moderate | confirmed-lean | 89 | The definition of a trivial SCC is unsatisfiable as written | R13 |
| E09 | moderate | confirmed-lean | 89 | The maintained reachability is the transitive (not reflexive-transitive) closure | R14 |
| E10 | moderate | confirmed-lean | 94 | The contract of nuutilaReachSCC is unspecified | R25 |
| E11 | minor | confirmed-audit | 92 | Successor lists are used outside Nuutila's algorithm | R26 |
| E12 | moderate | confirmed-audit | 96 | The text analyses a reachFrom dictionary and a traversal that Algorithm 2 does not contain | R04, R06 |
| E13 | moderate | confirmed-audit | 98 | The released implementation differs from the printed algorithms | R04 |
| E14 | minor | confirmed-lean | 103 | Figure 3 omits the edge 1 -> 3 (hand-edited relative to the generator output) | R06, R39 |
| E15 | minor | confirmed-lean | 102 | Appendix A narrative does not match line 9 and the final reach sets | R39 |
| E16 | minor | confirmed-lean | 97 | The transitive tournament is not the storage maximizer | R05, R38 |
| E17 | minor | confirmed-lean | 89 | Denser graphs have fewer, larger SCCs, not more | R42 |
| E18 | moderate | confirmed-audit | 90 | Transitive-closure complexities stated as quadratic | R07 |
| E19 | minor | confirmed-audit | 90 | Some cited dynamic-graph bounds are imprecise | R07 |
| E20 | moderate | confirmed-lean | 104 | Per-edge filtering of a deletion batch is unsound | R41 |
| E21 | moderate | confirmed-lean | 104 | Netting intermixed batches needs a validity precondition | R41 |
| E22 | minor | confirmed-lean | 104 | Self-loop deletions cannot simply be filtered out of a batch | R41 |
| E23 | minor | confirmed-audit | 89 | Amortized versus worst-case terminology | R43 |
| E24 | minor | confirmed-audit | 99 | Figure 1 data contradicts 'the incremental was slower than a single offline computation' in all cases | R08 |
| E25 | minor | confirmed-lean | 105 | The n^2/2 random edges guarantee depends on the edges being distinct | R08 |
| E26 | minor | confirmed-audit | 98 | Function counts in Section 5 include calls.gdl | R08 |
| E27 | minor | confirmed-audit | 98 | Released benchmark harness cannot run the real-CFG experiment | R08 |
| E28 | moderate | confirmed-lean | 104 | Released do_inc_batch_reach_scc is incorrect for batches of cycle-closing edges (repaired) | X04, X19 |
| E29 | moderate | confirmed-lean | 96 | Released nuutila_reach_scc re-sorts and re-tests the popped set after every pop (quadratic merge), exceeding the stated deletion bound | X18 |

## E01 - Algorithm 2, line 13 chooses from the empty set P

*major; confirmed-lean; p. 95, Algorithm 2 (RemoveEdgeReachSCC), lines 11-13*

> 11: Q <- { x | x in subscc }; P <- {} ... 13: v <- any of { w | w in P, (reach[w] \ {w}) cap Q = {} }

**Problem.** P is set to the empty set at line 11 and nothing in the loop of lines 12-17 adds to P, so the choice at line 13 is from the empty set and the loop is undefined. reach[w] is also undefined for the new sub-component roots at that point.

**Correction.** Choose v from Q: v <- any of { w in Q | (subreach[w] \ {w}) cap Q = {} }, i.e. process the new sub-components sink-first; equivalently, take them in the reverse topological order in which Nuutila's algorithm emits them (needed for the claimed cost, see E06).

**Evidence.** evidence/planning/precheck.py needs exactly this repair to run the split branch at all (confirming rounds: R03, R24)

## E02 - Algorithm 2 never propagates reachability after splitting an SCC

*major; confirmed-lean; p. 95, Algorithm 2, lines 11 and 20-25*

> 11: ... P <- {} ... 20: V <- {} ... 21: while P != {} do

**Problem.** In the split branch P stays empty, so the back-propagation loop (lines 21-25) does not run and every component that reaches the split SCC keeps stale reachability. The paper's own Appendix A example is a counterexample: after deleting (5,3) the component of vertex 2 still lists 3, 4 and 9 as reachable although 2 now reaches only {5,6,7,8,10}.

**Correction.** Save S0 <- scc[x_c] before line 10 (line 17 empties S). After the loop of lines 12-17 set P <- { lp.find(z) | w in S0, z in pred[w], z notin S0 } and keep R = reach[x_c] cup {x_c} from line 9; then run lines 20-25 unchanged (with the E04 fix).

**Evidence.** evidence/planning/precheck.py: 'after del (5,3) ok: False', root 2 keeps [3,4,...,9,10] (confirming rounds: R03, R24, R29, R39)

## E03 - Seeding the propagation with the new sub-components (as the Appendix A prose suggests) is also wrong

*major; confirmed-lean; p. 102, Appendix A, last sentences; Algorithm 2 line 23*

> Afterwards, predecessor-based propagation starts from the new SCCs, to allow precise subtractive operations to recompute reachability sets

**Problem.** If P is seeded with the new sub-component roots, line 23 removes from reach[v] every vertex of R that no successor component reaches. For a non-trivial new sub-component its own vertices lie in R but in no successor's reach, so they are deleted although v still reaches them.

**Correction.** Seed P with the external predecessor components of the original SCC only (E02). The new sub-components already receive exact reachability at line 16.

**Evidence.** reasoned in planning; needs a concrete counterexample (confirming rounds: R03, R24)

## E04 - Visited test compares a vertex with a set of roots; roots are revisited exponentially often

*major; confirmed-lean; p. 94, Algorithm 1 line 17; Algorithm 2 line 24; Section 4 p. 96*

> 17: P <- P cup { lp.find(z) | exists w in scc[v] : z in pred[w] and z notin scc[v] and z notin V }

**Problem.** V collects SCC roots but the test is on the predecessor vertex z. A predecessor that is a non-root member of an already visited component re-inserts that component, which is processed again and re-inserts its own predecessors. Results stay correct for Algorithm 1, but the claim 'SCC root nodes are visited a maximum of one time when propagating reachability information in the incremental algorithm' (p. 96) fails; visits can be exponential in n.

**Correction.** Test the component: lp.find(z) notin V (as the released sccreach.py does). Then every root is processed at most once and the O(m+n^2) incremental bound can hold (subject to E07).

**Evidence.** evidence/planning/precheck.py: 2^(k+1)-1 visits on 4k+2 vertices (k=1..8), always correct (confirming rounds: R03, R05, R22, R35)

## E05 - The deletion bound O(m+n^2) does not hold for Algorithm 2 as specified

*major; confirmed-lean; p. 96, Section 4, decremental analysis; abstract; contributions*

> This still makes the worst case total update time O(m+n^2).

**Problem.** (a) Line 23 forms, for every visited ancestor v, the union over successor components c of reach[c] cup {c}; summed over ancestors this is Theta(n*m) on a layered family (k ancestors each with k successors whose reach sets have k entries, m = Theta(k^2)). (b) nuutilaReachSCC with reachability on the split SCC must compute the transitive closure of an arbitrary DAG placed behind a hub edge inside S; with set unions this costs Theta(|S| * m_S).

**Correction.** State the deletion bound as O(n*m + n^2) = O(n(n+m)) per update for the algorithm as specified, plus the cost of the SCC/closure subroutine on the split component (also O(|S| * m_S) for set-union closure). The insertion bound O(m+n^2) stands after E04 and E07.

**Evidence.** reasoned in planning; requires the frozen cost model (confirming rounds: R05, R36, R37, X06)

## E06 - The selection rules of Algorithm 2 do not match the analysed DFS order

*moderate; confirmed-audit; p. 95, Algorithm 2 lines 13 and 22; Section 4 p. 96*

> 22: v <- any of { w | w in P, (reach[w] \ {w}) cap P = {} }

**Problem.** Evaluated as written, each selection scans P and the reach sets, O(|P| n) per step and O(n^3) overall. The analysis instead assumes predecessors are traversed and processed in DFS postorder in O(m+n).

**Correction.** Process the ancestors in reverse topological order obtained by one DFS over predecessor components (successors first), and the new sub-components in Nuutila's emission order. Prove both orders satisfy the selection rule.

**Evidence.** reasoned in planning (confirming rounds: R18, R36)

## E07 - Union-find: the O(alpha(n)) justification is wrong; O(1) queries rest on a depth-2 invariant that the printed algorithm has and the released code lacks

*moderate; confirmed-lean; p. 92, Section 3 first paragraph; Section 4 p. 96; Table 1 queries p. 93; abstract*

> The Union-Find disjoint set data structure with the usual path compression but rank specified by order of arguments ... Any Union-Find data structure operation takes O(m alpha(n))

**Problem.** The paper states that any Union-Find operation takes O(m alpha(n)) and is essentially O(1), but the union links by argument order with path compression only, for which the inverse-Ackermann bound does not hold. For Algorithm 1 as printed, line 8 applies find to every vertex of reach[y_c] U {y_c}, which contains every vertex of every merged component, so before each union all merged vertices point directly at their root and the forest never exceeds depth 2 (512 merges: depth 2; 200 random insert/delete sequences: depth 2); a find is O(1) worst-case, for a reason other than the one cited. The released implementation performs no such finds (its merge loop only tests roots) and the same merge sequence builds a chain of depth n-1 (511 for 512 merges), so one query costs Theta(n).

**Correction.** State the depth <= 2 invariant (it follows from lines 8, 11 and 15) as the reason for O(1) queries instead of the inverse-Ackermann bound, or use union by rank; add the compressing finds of line 8 (or a root array) to the implementation. With union by rank (the variant X05 refines) the bound is proved in Lean (X11): any sequence of k finds/unions visits at most (3 alpha(n)+5) k nodes (UnionFind.RUF.Run.total_cost, potential method of Tarjan 1975 / CLRS 21.4), and the dynamic algorithm's total, union-find nodes included, is bounded in dynamic_uf_time (X12).

**Evidence.** sccreach.py/graph.py read in planning (confirming rounds: R05, R07, R31, R33, X05)

## E08 - The definition of a trivial SCC is unsatisfiable as written

*moderate; confirmed-lean; p. 89, Section 1, definitions*

> a node x where (x,x) notin E and there is no y in V (x ->* y and y ->* x)

**Problem.** With the reflexive closure ->* the choice y = x always satisfies x ->* y and y ->* x, so no node is trivial.

**Correction.** Require y != x (or use the transitive closure ->+): x is trivial iff (x,x) notin E and there is no y != x with x ->* y and y ->* x; equivalently, iff x does not reach itself by a path of length >= 1.

**Evidence.** reading (confirming rounds: R13)

## E09 - The maintained reachability is the transitive (not reflexive-transitive) closure

*moderate; confirmed-lean; p. 89, Section 1; Table 1 and queries p. 93; Figure 2 p. 102*

> Reachability ... can be defined as the existence of any path s ->* t

**Problem.** reach[r] contains exactly the vertices reachable by paths of length >= 1 (Figure 2: 1 notin reach[1], while 3,4 in reach[4]); the query 'x reaches y' therefore answers false for x = y unless x lies on a cycle. The paper never says so and its ->* reads as reflexive.

**Correction.** Define reach by paths of length >= 1 and state the query semantics explicitly; 'x reaches x' holds iff x is in a non-trivial SCC.

**Evidence.** reading (confirming rounds: R14)

## E10 - The contract of nuutilaReachSCC is unspecified

*moderate; confirmed-lean; p. 94, Section 3 bullet list; Algorithm 2 lines 7, 13, 16*

> nuutilaReachSCC implements Nuutila's algorithm, returns SCCs and reachability information

**Problem.** Algorithm 2 depends on (i) components keyed by a member root, (ii) subreach[r] being the vertices reachable by paths of length >= 1 inside subGraph(S) (own vertices iff non-trivial), and (iii) for the cost analysis, a sink-first emission order. None of this is stated.

**Correction.** State the contract (i)-(iii); any SCC algorithm plus closure meeting it can be used.

**Evidence.** reading (confirming rounds: R25)

## E11 - Successor lists are used outside Nuutila's algorithm

*minor; confirmed-audit; p. 92, Section 3, after the four cases*

> Only the predecessor adjacency lists for the graph are necessary for our part of the algorithm as the successor information is only used in Nuutila's algorithm

**Problem.** Algorithm 2 lines 16 and 23 use succ directly, and its Data line lists succ.

**Correction.** Say that both adjacency lists are maintained; succ is used by the decremental rebuild and subtraction steps.

**Evidence.** reading (confirming rounds: R26)

## E12 - The text analyses a reachFrom dictionary and a traversal that Algorithm 2 does not contain

*moderate; confirmed-audit; p. 96, Section 4 decremental paragraph; Appendix A p. 102*

> the expected worst case O(n^2) union operations when building the reachFrom dictionary

**Problem.** Algorithm 2 has no reachFrom structure and no 'single topological ordered predecessor-based traversal' computing the SCCs that reach the target. Both describe the released implementation (sccreach.py do_dec_reach_scc), so the analysis and the prose do not match the printed pseudocode.

**Correction.** Analyse the printed (corrected) algorithm, or print the implemented one; align Appendix A prose with whichever is printed.

**Evidence.** sccreach.py read in planning (confirming rounds: R04, R06)

## E13 - The released implementation differs from the printed algorithms

*moderate; confirmed-audit; p. 98, Section 5, repository paragraph [dyngraphrepo]*

> The public Git repository contains the Python 3 implementation, including sccreach.py

**Problem.** sccreach.py prunes incremental propagation at components that already reach y_c and tests visits by root; its decremental update first checks whether x still reaches y inside the SCC, gives every new sub-component the full old external reach, then removes unreachable components using memoized backward reachability (reachFrom). The experiments therefore measure an algorithm different from Algorithms 1-2 as printed.

**Correction.** State the differences, or print the implemented algorithm. Whether the implementation is correct is checked separately (differential tests; optional Lean port).

**Evidence.** sccreach.py read in planning (confirming rounds: R04)

## E14 - Figure 3 omits the edge 1 -> 3 (hand-edited relative to the generator output)

*minor; confirmed-lean; p. 103, Appendix A, Figure 3*

> The digraph with edge (5, 3) added.

**Problem.** Edge 1->3 is in Figure 2 and is never removed. The released generator (sccreach.paper_inc_dec_scc) prints it in the Figure 3 graph (15 edges), but the TeX source sccreachinc.dot and the published page 103 draw only 14. The SCC DAG and labels of Figure 3 are unaffected because 1->5 already gives r1->r7. Also, Figure 4 labels the component {5,6,7} with root 5 while the generator (Nuutila) gives root 7, and the generator draws the whole graph where the figure shows the induced sub-graph; harmless, but the figure is not reproducible from the code.

**Correction.** Add 1 -> 3 to Figure 3.

**Evidence.** source/journal_tex/sccreachinc.dot has no '1->3' (confirming rounds: R06, R39)

## E15 - Appendix A narrative does not match line 9 and the final reach sets

*minor; confirmed-lean; p. 102, Appendix A*

> components 8, 9 and 10 are ignored since they do not reach component 4 ... all of them are included in the new reachability sets

**Problem.** Line 9 keeps components that reach the source component 7 (x_c), not component 4. After the deletion, component 9 is reachable from {3,4} but not from {5,6,7}, so not 'all of them' enter every new reach set.

**Correction.** Say 'do not reach the source component 7', and 'each is included in the reach sets of the new components that reach it'.

**Evidence.** reading + Figure 2 data (confirming rounds: R39)

## E16 - The transitive tournament is not the storage maximizer

*minor; confirmed-lean; p. 97, Section 4, space paragraph*

> The worst case storage and time complexity thereby occurs in a DAG where ... each node connects to every other node with a larger label.

**Problem.** That DAG stores n(n-1)/2 reach entries. The maximum of the total reach storage is n(n+1)/2 (closure a total order with every vertex on a self-loop); among loopless graphs it is n(n-1)/2 + 1 (e.g. the last two vertices form a 2-cycle). The Theta(n^2) conclusion is unaffected.

**Correction.** Say the DAG attains Theta(n^2) storage, and give the exact maxima if wanted.

**Evidence.** planning arithmetic (confirming rounds: R05, R38)

## E17 - Denser graphs have fewer, larger SCCs, not more

*minor; confirmed-lean; p. 89, Section 1*

> the more dense a graph becomes, then SCCs in the graph become more or larger

**Problem.** Edge insertion only merges SCCs: the partition coarsens and the number of SCCs never increases.

**Correction.** Under edge insertions SCCs become fewer and larger, and the set of vertices in non-trivial SCCs never shrinks.

**Evidence.** reading (confirming rounds: R42)

## E18 - Transitive-closure complexities stated as quadratic

*moderate; confirmed-audit; p. 90, Section 2 (Nuutila, Purdom) and p. 91 (DFS/BFS from every node)*

> the addition of transitive closure has the worst case same complexity of its space and time which is O(n^2) ... O(n^2 + nm) reducing it to quadratic

**Problem.** SCC-based transitive closure takes O(n*m)-type time in the worst case; it is quadratic only for m = O(n). A worst-case O(n^2) closure for dense digraphs would beat Boolean matrix multiplication. To verify against Nuutila 1994 and Purdom 1970.

**Correction.** Quote the cited bounds exactly (e.g. O(n*m) worst case, or expected/average bounds where that is what the sources prove).

**Evidence.** needs literature check (confirming rounds: R07)

## E19 - Some cited dynamic-graph bounds are imprecise

*minor; confirmed-audit; p. 90, Section 2*

> Bernstein et al. show a method to solve only the decremental SCC algorithm in O(m) time using ES-trees

**Problem.** To verify: the STOC 2019 result is near-linear expected total update time (randomized), not O(m); also check the stated bounds and their amortized/worst-case/randomized status for Chechik et al., King, Demetrescu-Italiano, Sankowski, Roditty, Henzinger et al., Karczmarz-Smulewicz.

**Correction.** Use the exact bounds and qualifiers from each source.

**Evidence.** needs literature check (confirming rounds: R07)

## E20 - Per-edge filtering of a deletion batch is unsound

*moderate; confirmed-lean; p. 104, Appendix B, decremental filtering*

> optionally traversal reachability checks can filter out edges within a component where the source still reaches the target via a longer path

**Problem.** If each edge is checked in the graph minus that edge only, two edges can each be filtered although deleting both splits the SCC: S = {a,b,c} with a->b, c->b, a->c, c->a, b->a; deleting a->b leaves a->c->b, deleting c->b leaves c->a->b, deleting both leaves b unreachable.

**Correction.** Check 'the source still reaches the target' in the graph after the whole batch has been deleted.

**Evidence.** hand counterexample (confirming rounds: R41)

## E21 - Netting intermixed batches needs a validity precondition

*moderate; confirmed-lean; p. 104, Appendix B, last paragraph*

> filtering out additions and deletions of identical edges, followed by dividing it into separate sets of edge additions and edge deletions

**Problem.** Cancelling an addition against a deletion of the same edge is correct only if every operation changes the edge set. Otherwise, e.g. delete(e) then add(e) for an absent e is cancelled although the final graph contains e.

**Correction.** Require valid operation sequences, or define the net effect of each edge by its last operation.

**Evidence.** hand counterexample (confirming rounds: R41)

## E22 - Self-loop deletions cannot simply be filtered out of a batch

*minor; confirmed-lean; p. 104, Appendix B*

> In the decremental context, self-loops should be filtered out

**Problem.** Deleting the self-loop of a singleton component removes x from reach[x] (Algorithm 2 lines 1-3), so it must still be applied, just outside the SCC machinery.

**Correction.** Say self-loops are applied separately in O(1) each and excluded from the SCC rebuild.

**Evidence.** reading (confirming rounds: R41)

## E23 - Amortized versus worst-case terminology

*minor; confirmed-audit; p. 89, Section 1*

> Although the worst-case amortized time complexity of the algorithm can seem less than ideal

**Problem.** Elsewhere the bounds are stated as worst case per update; only the union-find part is amortized (and see E07).

**Correction.** Use 'worst-case per update' consistently and flag the union-find amortization.

**Evidence.** reading (confirming rounds: R43)

## E24 - Figure 1 data contradicts 'the incremental was slower than a single offline computation' in all cases

*minor; confirmed-audit; p. 99, Section 5, last paragraph*

> Unsurprisingly in all the cases ... the incremental was slower than a single offline computation.

**Problem.** In the published Figure 1 table (data3.csv) the incremental time is below the single offline time for n = 2, 3, 4, 5. The other two comparisons (both below cumulative offline; decremental slower than incremental) hold on every row of all three tables.

**Correction.** Qualify: 'except for the smallest graphs (n <= 5)'.

**Evidence.** evidence/planning/datacheck.py (confirming rounds: R08)

## E25 - The n^2/2 random edges guarantee depends on the edges being distinct

*minor; confirmed-lean; p. 105, Appendix C*

> This number of edges guarantees at least one non-trivial SCC will be present.

**Problem.** Any digraph with more than n(n-1)/2 distinct edges has a cycle or a self-loop, and floor(n^2/2) > n(n-1)/2 for n >= 2, so the claim holds when the edges are distinct. The released random_digraph rejects repeated pairs (edgeset), so they are distinct; the paper does not say so, and self-loops count as non-trivial SCCs here. (For n = 1 there are no edges.)

**Correction.** State that the n^2/2 edges are distinct and that a self-loop counts as a non-trivial SCC (and n >= 2).

**Evidence.** Lean: SccReach.Appendix.RandomGraphs.random_graph_nontrivial. (confirming rounds: R08)

## E26 - Function counts in Section 5 include calls.gdl

*minor; confirmed-audit; p. 98, Section 5, real control flow graphs*

> sendmail (1,599 functions), smbd (799), and vsftpd (705) ... explorer.exe (11,703), kernel32.dll (2,533), and user32.dll (2,651)

**Problem.** The numbers equal the .gdl file counts of cfgs/<program>, which include the call graph calls.gdl; the function (func_*.gdl) counts are 1598, 798, 704, 11702, 2532, 2650. Moreover get_real_cfgs keeps only graphs with at least one edge and non-numeric node names are rejected.

**Correction.** State the counts as 1,598, 798, 704, 11,702, 2,532 and 2,650 functions (or 'files').

**Evidence.** Files: evidence/R08/empirical_audit.json. (confirming rounds: R08)

## E27 - Released benchmark harness cannot run the real-CFG experiment

*minor; confirmed-audit; p. 98, Section 5 / released repository*

> The public Git repository contains the Python 3 implementation, including sccreach.py, the test.py benchmarking harness

**Problem.** timing_dyn_scc_reach stores results[c] where c is a list of edges in experiment 2, which raises TypeError: unhashable type 'list'. The figure data therefore come from an earlier or modified harness. At the ICAI2026 tag the call in test.scc_timing is commented out (#sccreach.timing_dyn_scc_reach), and the function in sccreach.py (identical to the tag) contains the failing results[c] lookup; the call was enabled only after the release.

**Correction.** Key the results by index or graph size; artifact note, not a mathematical erratum.

**Evidence.** Files: evidence/R08/empirical_audit.json. (confirming rounds: R08)

## E28 - Released do_inc_batch_reach_scc is incorrect for batches of cycle-closing edges (repaired)

*moderate; confirmed-lean; p. 104, Appendix B, incremental batch methods / released sccreach.py*

> The second method uses Nuutila on the subgraph induced only by the filtered added edges and any components reachable from source or target nodes of these edges

**Problem.** The released do_inc_batch_reach_scc (identical to the ICAI2026 tag) first runs a pre-merge loop 'edgescomp' that tests each batch edge against the reachability of the graph before the batch, so edges closing a cycle only through other batch edges are missed, and merges components pairwise without re-examining them. On 5-vertex acyclic graphs with two cycle-closing edges it returns a state violating the invariant: example A (base 0->1,0->2,0->3,4->1; batch 1->0,2->0) leaves reach[4] without 3; example B (base 1->3,1->4,2->0,2->4,3->0; batch 0->2,4->1) leaves vertices 3 and 0 in different components although they lie on a common cycle. Both failures are independent of the iteration order of the batch and of fullrebuild. The semantic batch lemmas (condensation_insert_commutes, batchInsert_merge_local) are unaffected. (An earlier hypothesis, that the final propagation lacked reach[z], was inaccurate: the cause is the stale pre-merge loop.)

**Correction.** Minimal repair, applied in the repository sccreach.py (the tag copy source/implementation/sccreach.py is kept as released): remove the edgescomp pre-merge loop and send every cross-component batch edge to edgesprop as (find x, find y); a single resulting pair calls do_inc_reach_scc; otherwise Nuutila runs on the condensation (all roots with fullrebuild=True, the roots among the edge ends and their reach sets otherwise), followed by the existing closing loops. The redundant 'reach[v] |= reach[z]' of the merge loop is dropped (it is cubic on a path and the node set is already closed under successors). The repaired algorithm is proved correct for both fullrebuild variants and every iteration order (IncRunB.correct, exists_full, exists_part) and costs at most b(3n+7)+8n^2+10n+7+(4n+10)m (IncRunBC.cost_le); the offline recomputation, the reference of the paper, is correct (offlineOf_inv) and costs O(nm) (offline_cost_le). Differential test of 117440 instances: the repaired code has 0 failures, the released code fails.

**Evidence.** Lean: SccReach.Appendix.IncBatchRefute.result_A_matches, SccReach.Appendix.IncBatchRefute.not_inv_A_order1, SccReach.Appendix.IncBatchRefute.not_inv_A_order2, SccReach.Appendix.IncBatchRefute.result_B_matches, SccReach.Appendix.IncBatchRefute.not_inv_B_order1, SccReach.Appendix.IncBatchRefute.not_inv_B_order2, SccReach.Appendix.IncBatchRefute.inv0_A, SccReach.Appendix.IncBatchRefute.inv0_B, SccReach.Appendix.IncBatchRefute.initCS_inv, SccReach.IncRunB.correct, SccReach.IncRunB.exists_full, SccReach.IncRunB.exists_part, SccReach.IncLoops3.exists, SccReach.Bridge.inv_of_run, SccReach.IncRunC.cost_le, SccReach.IncRunBC.cost_le, SccReach.IncRunBC.exists_full, SccReach.IncRunBC.exists_part, SccReach.offlineOf_inv, SccReach.offline_cost_le. (confirming rounds: X04, X19)

## E29 - Released nuutila_reach_scc re-sorts and re-tests the popped set after every pop (quadratic merge), exceeding the stated deletion bound

*moderate; confirmed-lean; p. 96, Section 4, deletion bound O(nm+n^2) / released sccreach.py nuutila_reach_scc*

> the deletion costs O(nm + n^2)

**Problem.** In the released nuutila_reach_scc (identical to the ICAI2026 tag) the loop 'for x in sorted(l, reverse=True, key=...)' that merges reach[x] and sccs[x] into reach[v] is nested inside 'while len(sc) != stackheight[v]'. After each pop the whole accumulated set l is sorted and tested again, so a root that closes over r distinct successor components performs r(r+1)/2 membership tests and r sorts of growing length (Theta(r^2 log r) work). A hub with r sink successors has n = r+1 and m = r, so the oracle call alone costs Theta(n^2 log n), above the claimed O(nm + n^2) = O(n^2) by a logarithmic factor. The output is unchanged: the repeated passes only retest elements already in reach[v] (differential test on 19094 instances, evidence/X18/fix_check.log; Lean: mergeLoop_eq_mergeFix). With the loop moved out of the while, the work of the oracle is at most 3n + (3n+2)m (nuutila_work_le).

**Correction.** Dedent the sorted(...) loop one level so that it runs once after the while loop has popped the component (one-line minimal fix, applied in the repository sccreach.py; the tag copy source/implementation/sccreach.py is kept as released). The deletion and the deletion batch then cost O(nm + n^2) (+ b n for a batch of b edges) including the real work of the oracle (removeEdgeFix_cost_machine, DecRunBC.cost_le).

**Evidence.** Lean: SccReach.Nuutila.mergeLoop_eq_mergeFix, SccReach.Nuutila.mergeLoopC_quadratic, SccReach.Nuutila.mergeFixC_le, SccReach.Nuutila.nuutila_work_le, SccReach.Complexity.nuutilaOn_work_le, SccReach.Complexity.removeEdgeFix_cost_machine, SccReach.DecRunBC.cost_le. (confirming rounds: X18)

## Status legend

- **candidate**: found by reading during planning; unconfirmed
- **candidate-prechecked**: reproduced by a planning-time scratch script (evidence/planning); NOT admissible evidence
- **confirmed-computational**: reproduced by a round's Python evidence (non-admissible for formal claims)
- **confirmed-lean**: a Lean theorem in sccreach/formal proves the defect and the correction (admissible)
- **confirmed-audit**: literature/data/figure audit with recorded sources (non-Lean by nature)
- **rejected**: investigated and found not to be an erratum; keep the record and the reason
- **merged**: folded into another erratum (field merged_into)
