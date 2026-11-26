# Claim inventory (generated)

Generated from `claims.json`; do not edit by hand. Target: published version, Annales Mathematicae et Informaticae 63 (2026) 88-106 (source/published/88_106.pdf); quotes taken from source/journal_tex/icaiincreachsccfullpaperfinal.tex.

| Class | Meaning | Count |
|---|---|---|
| DEF | definition or convention to encode faithfully (with clarification if the paper is ambiguous) | 7 |
| PROVE | mathematical statement expected true as stated; prove in Lean | 47 |
| CORRECT | statement expected false or ill-defined as printed; Lean refutation of the literal reading + Lean proof of the corrected statement | 20 |
| COST | complexity or space claim; prove (or refute) in the frozen Lean cost model | 13 |
| EXAMPLE | concrete instance; check in Lean by evaluation (decide/rfl, no native_decide) | 4 |
| CITED | statement about cited literature; citation audit (non-Lean) unless the paper relies on it mathematically | 17 |
| EMPIRICAL | experimental statement; reproducibility/data audit (non-Lean) | 10 |
| INFORMAL | motivation, opinion or heuristic; recorded with a rationale, not formalized | 39 |

Status: audited 28, classified-informal 39, proved 77, proved-corrected 13

| ID | p. | Class | Status | Quote | Lean target / artifact | Rounds | Errata |
|---|---|---|---|---|---|---|---|
| ABS-1 | 88 | COST | proved-corrected | supports O(1) reachability queries while updates have worst-case complexity O(m+n^2) | see INT-11 | R33, R34, R36, R37 | E05, E07 |
| ABS-2 | 88 | PROVE | proved | the method is simple, deterministic | Dynamic.semantics_independent_of_choices | R30 | - |
| ABS-3 | 88 | EMPIRICAL | audited | significantly outperforms repeated offline recomputation in practical scenarios | audit/EMPIRICAL_AUDIT.md [closure: audit/EMPIRICAL_AUDIT.md EXP-4/EXP-5 verdicts] | R08 | - |
| INT-1 | 89 | DEF | proved | An unweighted directed graph (digraph) is an ordered pair G=(V,E) ... directed edges in E in the form (x,y) | Digraph (self-loops allowed, simple edge set) | R12 | - |
| INT-2 | 89 | CORRECT | proved-corrected | Reachability ... can be defined as the existence of any path s ->* t | Reaches (paths of length >= 1) and ReachesRefl; query semantics theorem | R12, R14 | E09 |
| INT-3 | 89 | DEF | proved | A strongly connected component (SCC) ... is defined as a maximal set of nodes S where all nodes are reachab... | SameSCC, scc_is_maximal | R13 | - |
| INT-4 | 89 | CORRECT | proved-corrected | A non-trivial SCC is one where ... \|S\|>1 or a single node x which has a self-loop ... (x,x) notin E ... n... | Nontrivial, nontrivial_iff_reaches_self; literal_trivial_unsatisfiable | R13 | E08 |
| INT-5 | 89 | PROVE | proved | If every SCC is collapsed into a single representative node with only its inter-SCC edges remaining, then t... | condensation_acyclic | R13 | - |
| INT-6 | 89 | PROVE | proved | Any element of an SCC can be selected to be a root node for the SCC | Inv admits any root choice; queries independent of root choice | R14 | - |
| INT-7 | 89 | PROVE | proved | the relationship between the number of edges and vertices as m <= n^2 | edgeCount_le_sq | R12 | - |
| INT-8 | 89 | INFORMAL | classified-informal | Although the worst-case amortized time complexity of the algorithm can seem less than ideal, in practice, t... | rationale: performance judgement | R43 | E23 |
| INT-9 | 89 | INFORMAL | classified-informal | optimized variants which use batching ... can often significantly improve update throughput | rationale: performance judgement; batching correctness in APB-* | R43 | - |
| INT-10 | 89 | CORRECT | proved | it is trivially shown that the more dense a graph becomes, then SCCs in the graph become more or larger | insert_coarsens_scc, sccCount_antitone, nontrivialSet_monotone | R42 | E17 |
| INT-11 | 89 | COST | proved-corrected | yielding O(1) query time and worst-case O(m+n^2) update complexity | query_cost_rootArray, addEdge_cost_le, removeEdge_cost_le (corrected bounds), removeEdge_lit_cost_lower | R33, R34, R36, R37 | E05, E07 |
| INT-12 | 89 | INFORMAL | classified-informal | for dense graphs, it is well known that SCCs are a performant method to compute transitive closure | rationale: folklore performance statement (see E18 for the bound) | R43 | E18 |
| INT-13 | 89 | CITED | audited | SCCs have also been used as abstraction units in logical encodings | audit/CITATION_AUDIT.md | R07 | - |
| REL-1 | 90 | CITED | audited | Tarjan's algorithm ... time complexity is O(m+n) ... storage complexity is n(2+5w) | audit/CITATION_AUDIT.md | R07 | - |
| REL-2 | 90 | CITED | audited | Nuutila and Soisalon-Soininen ... space complexity improvement to n(1+4w) | audit/CITATION_AUDIT.md | R07 | - |
| REL-3 | 90 | CITED | audited | the addition of transitive closure has the worst case same complexity of its space and time which is O(n^2) | audit/CITATION_AUDIT.md | R07 | E18 |
| REL-4 | 90 | CITED | audited | Purdom had previously shown a similar method ... to also run in O(n^2) | audit/CITATION_AUDIT.md | R07 | E18 |
| REL-5 | 90 | CITED | audited | Pearce improved the space efficiency of Tarjan's algorithm further to n(1+3w) | audit/CITATION_AUDIT.md | R07 | - |
| REL-6 | 90 | CITED | audited | Haeupler et al. show how to incrementally maintain topological ordering and SCCs in O(m^{3/2}) | audit/CITATION_AUDIT.md | R07 | - |
| REL-7 | 90 | CITED | audited | Georgiadis et al. ... incremental SCCs ... hyperloop nesting forest ... strong bridge with O(n) time comple... | audit/CITATION_AUDIT.md | R07 | - |
| REL-8 | 90 | DEF | proved | A strong bridge is an edge whose deletion would increase the number of SCCs | StrongBridge; strongBridge_endpoints_same_scc | R42 | - |
| REL-9 | 90 | CITED | audited | Bernstein et al. show a method to solve only the decremental SCC algorithm in O(m) time ... previous best .... | audit/CITATION_AUDIT.md | R07 | E19 |
| REL-10 | 90 | CITED | audited | Karczmarz and Smulewicz give a randomized fully dynamic SCC data structure with ... O(n^{1.529}) worst-case... | audit/CITATION_AUDIT.md | R07 | E19 |
| REL-11 | 91 | COST | proved | Floyd-Warshall ... O(n^3) time ... O(n^2) space ... This will be the worst-case space complexity for the re... | reachStorage_le_sq (space part only; Floyd-Warshall itself CITED) | R07, R38 | - |
| REL-12 | 91 | CORRECT | proved | starting with every node in the graph which gives a time complexity of O(n^2+nm) reducing it to quadratic | allSources_exists, allSources_cost, allSources_total (X14: counted worklist DFS from every node, O(n^2+nm)) | R07, R42 | E18 |
| REL-13 | 91 | CITED | audited | Even and Shiloach ... O(mn) ... maintaining a BFS tree in a fully dynamic setting is still an open problem ... | audit/CITATION_AUDIT.md | R07 | E19 |
| REL-14 | 91 | CITED | audited | King ... O(n^2 log n) ... Demetrescu and Italiano ... O(n^2) ... initialization time of O(n^3) ... Sankowsk... | audit/CITATION_AUDIT.md | R07 | E19 |
| REL-15 | 91 | INFORMAL | classified-informal | Union-Find has been the basis for all efficient incremental algorithms while ES-trees have been the basis f... | rationale: survey generalization | R43 | - |
| REL-16 | 92 | PROVE | proved | it can also be assumed a virtual root node of the graph which connects implicitly to all nodes is present, ... | virtualRoot_trivial, virtualRoot_preserves_scc_and_reach | R42 | - |
| ALG-1 | 92 | PROVE | proved | Union-Find ... usual path compression but rank specified by order of arguments ... unmerge ... merely reset... | UnionFind.unmerge_correct, UnionFind refinement of root map | R31 | E07 |
| ALG-2 | 92 | INFORMAL | classified-informal | in compilers and static analysis, edge addition tends to be much more common than edge deletion | rationale: domain observation | R43 | - |
| ALG-3 | 92 | PROVE | proved | Self-loops are considered as though they do not affect SCCs, they do change reachability but only in that v... | selfLoop_insert_scc_eq, selfLoop_insert_reach, selfLoop_delete_scc_eq, selfLoop_delete_reach | R16, R17 | - |
| ALG-4 | 92 | PROVE | proved | Other trivial cases are when an edge is added between two nodes in an SCC, or when an edge is removed betwe... | insert_inside_scc_noop, delete_inside_scc_noop_of_still_reaches | R16, R17 | - |
| ALG-5 | 92 | PROVE | proved | detecting that an edge removal does not affect the SCC requires an offline reachability check | scc_intact_iff_source_reaches_target_within | R17 | - |
| ALG-6 | 92 | PROVE | proved | Four update cases are considered: (i) insertion merging SCCs, (ii) insertion without merge, (iii) deletion ... | updateCase classification is exhaustive and exclusive | R16, R17 | - |
| ALG-7 | 92 | CORRECT | audited | Only the predecessor adjacency lists for the graph are necessary for our part of the algorithm as the succe... | documented in RemoveEdgeFix (uses succ); errata note [closure: audit-only; E11 confirmed by transcription (progress/TRANSCRIPTION.md): lines 16 and 23 use succ] | R26 | E11 |
| ALG-8 | 92 | PROVE | proved | When an edge addition induces a merging of SCCs, it merely requires a query that the destination edge reach... | insert_merges_iff_target_reaches_source | R16 | - |
| ALG-9 | 92 | PROVE | proved | By traversing all reachable SCCs of the destination node's SCC which can also reach the source, the new com... | insert_new_scc_eq | R16 | - |
| ALG-10 | 92 | PROVE | proved | This will not lead to root node of the SCC being the same one that might be identified in an offline algorithm | covered by root-choice independence (INT-6) | R14 | - |
| ALG-11 | 92 | INFORMAL | classified-informal | but if it has not, the reachability information does not help break it into its smaller components | rationale: design motivation (reach of S is uniform over S) | R43 | - |
| ALG-12 | 93 | PROVE | proved | Nuutila's algorithm can be applied on the sub-graph of the SCC which had an edge removal | delete_scc_local_to_subgraph | R17 | - |
| ALG-13 | 93 | PROVE | proved | The reachability information in the incremental case is propagated backwards through the DAG of SCCs by add... | insert_reach_eq (new reach = old reach + R exactly for components reaching x) | R16 | - |
| ALG-14 | 93 | PROVE | proved | it can only be done by visiting all predecessor nodes in an order such that all successors to a given prede... | selection_rule_successors_first, dfsPostorder_successors_first | R18 | E06 |
| ALG-15 | 93 | INFORMAL | classified-informal | Other methods ... would use successor reaching sets to directly rebuild ... this leads to an O(n^3) algorithm | rationale: alternative not specified precisely enough to formalize | R43 | - |
| ALG-16 | 93 | DEF | proved | lp ... scc: Dictionary from SCC root elements to all elements in the SCC. reach: Dictionary from SCC root e... | State, Inv | R14 | E09 |
| ALG-17 | 93 | PROVE | proved | These data structures allow O(1) queries for locating the SCC ... enumeration of all nodes ... 'x reaches y... | query_correct, sccOf_correct, reachesSet_correct (+ costs in R33) | R14, R33 | E07, E09 |
| ALG-18 | 94 | CORRECT | proved | nuutilaReachSCC implements Nuutila's algorithm, returns SCCs and reachability information, and is used to r... | SccReachOracle spec; simpleOracle_meets_spec; nuutilaOracle_good (X03: the released nuutila_reach_scc, modelled as a recursion, meets the contract); X07: the released ITERATIVE explicit-stack code (machine mstep) halts and agrees with the recursive model for every key order, subg given or None (released_call_good, released_call_good_none) | R25, X03, X07 | E10 |
| ALG-19 | 94 | DEF | proved | pred[v] = {x \| (x,y) in E, y=v} ... succ[v] = {y \| (x,y) in E, x=v} ... subGraph(S) = (S, {(x, y) \| (x, ... | pred, succ, subGraph | R12 | - |
| ALG-20 | 94 | PROVE | proved | The Nuutila implementation is expected to be run only if the reachability between the two nodes in the comp... | covered by ALG-5 (early exit criterion) | R17 | - |
| A1-1 | 94 | PROVE | proved | if x = y ... if x in scc ... reach[x] <- reach[x] cup {y} ... return | addEdge_selfLoop_correct | R20 | - |
| A1-2 | 94 | PROVE | proved | xc <- lp.find(x); yc <- lp.find(y) ... if xc = yc return no SCC change | addEdge_sameSCC_correct | R20 | - |
| A1-3 | 94 | PROVE | proved | if xc in reach[yc] new SCC discovered ... lp.union(xc, v) ... scc.delete(v) ... reach.delete(v) | addEdge_merge_phase_correct | R20 | - |
| A1-4 | 94 | PROVE | proved | P <- {xc}; V <- {}; R <- reach[yc] cup {yc} (back-propagate reachability) ... remove some v from P | addEdgeLit_correct (all choice functions), addEdgeFix_correct | R21, R22 | E04 |
| A1-5 | 94 | CORRECT | proved-corrected | z notin scc[v] ... z notin V | addEdgeLit_visits_exponential; addEdgeFix_visits_le_one | R22, R35 | E04 |
| A1-6 | 94 | PROVE | proved | while P != {} ... remove some v from P | addEdgeLit_terminates (fuel adequacy), addEdgeFix_terminates | R19, R22 | - |
| A2-1 | 95 | PROVE | proved | if x = y ... if x in scc ... {x} = scc[x] ... reach[x] <- reach[x] \ {y} ... return | removeEdge_selfLoop_correct | R29 | - |
| A2-2 | 95 | PROVE | proved | S <- scc[xc] ... (subscc, subreach) <- nuutilaReachSCC(subGraph(S)) ... if \|subscc\| = 1 return | removeEdge_intact_correct | R27, R29 | - |
| A2-3 | 95 | CORRECT | proved | Q <- {x \| x in subscc}; P <- {} ... v <- any of {w \| w in P, (reach[w] \ {w}) cap Q = {}} | removeEdgeLit_line13_stuck; removeEdgeFix_rebuild_correct | R24, R27 | E01, E10 |
| A2-4 | 95 | CORRECT | proved | Q <- {x \| x in subscc}; P <- {} ... else ... P <- {xc}; R <- reach[yc] cup {yc} | removeEdgeRepaired_stale_on_appendixA; removeEdgeSeedNew_breaks_nontrivial; removeEdgeFix_correct | R24, R29 | E02, E03 |
| A2-5 | 95 | PROVE | proved | reach[v] <- reach[v] \ (R \ ... c != v (reach[c] cup {c}) | subtraction_step_correct (successors-first order); removeEdgeFix_correct; X08: the released deletion with check_reach, visited and reachFrom as proved machines (DecRunM.correct, MemoDFS.run_spec, WL.visited_spec, WL.checkReach_spec); X09: the released decremental batch do_dec_batch_reach_scc (DecRunB.correct) | R28, R29 | E04 |
| A2-6 | 95 | COST | proved | v <- any of {w \| w in P, (reach[w] \ {w}) cap P = {}} | selection_rule_exists (DAG); dfs order meets rule; cost in R36 | R18, R36 | E06 |
| A2-7 | 95 | PROVE | proved | while Q != {} ... while P != {} | removeEdgeFix_terminates; literal: stuck (E01); X08/X09: the machines halt for every iteration order and the released deletion and decremental batch have runs (DecRunM.exists, DecRunB.exists) | R23, R26 | E01 |
| COR-1 | 95 | PROVE | proved | Edge addition which induces a self-loop to a node in a non-trivial component requires no update. For a triv... | selfLoop lemmas (R16/R17) + A1-1, A2-1 | R16, R17, R20, R29 | - |
| COR-2 | 95 | COST | proved | Self-loop handling is obviously O(1) for both the incremental and decremental case | selfLoop_cost_const | R33 | - |
| COR-3 | 95 | PROVE | proved | The reachability information always represents a DAG given that any cycle has been collapsed to a single no... | Inv -> root reach relation acyclic | R13, R14 | - |
| COR-4 | 96 | PROVE | proved | The propagation order being correct is proven by the fact that the DFS provides a topological ordering for ... | dfsPostorder_successors_first | R18 | E06 |
| COR-5 | 96 | CORRECT | proved | The proofs are straight-forward based on these well-known properties and omitted for brevity | the formalization supplies them: addEdgeLit_correct, removeEdgeFix_correct; literal Algorithm 2 refuted | R21, R24, R29 | E01, E02, E03 |
| COR-6 | 96 | CORRECT | proved-corrected | Graph nodes are visited only once when computing SCC adjustments and SCC root nodes are visited a maximum o... | merge loop visits each root once; addEdgeLit_visits_exponential; addEdgeFix_visits_le_one | R22, R35 | E04 |
| COR-7 | 96 | COST | proved | The decremental or batching algorithm can require two visits when determining the new reachability information | removeEdgeFix_visits_le_two | R36 | - |
| COR-8 | 96 | CORRECT | proved-corrected | Any Union-Find data structure operation takes O(m alpha(n)) ... which makes any operation essentially O(1) | Run.total_cost (CLRS 21.4 potential argument for union by rank + path compression, (3 alpha(n)+5) per op, resets counted separately); dynamic_uf_time integrates it into the dynamic bound; unionFind_find_worst_linear (family reachable by Algorithm 1 without ranks); literature note T-vL 1984 | R07, R31, R33 | E07 |
| COR-9 | 96 | COST | proved | In the incremental case, merging SCCs requires O(n) ... O(n^2) ... propagating reachability ... O(m+n) ... ... | addEdgeFix_cost_le; addEdgeLit_cost_lower (exponential) | R34, R35 | E04, E07 |
| COR-10 | 96 | INFORMAL | classified-informal | The algorithm will be expected to perform favorably when edge insertions are expected to be frequent | rationale: performance expectation | R43 | - |
| COR-11 | 96 | COST | proved | determining if an SCC needs to be decomposed requires the worst case of DFS, e.g., O(m+n) operations | intactCheck_correct, intactCheck_cost_le | R17, R36 | - |
| COR-12 | 96 | CORRECT | proved-corrected | When decomposing ... the time complexity of Nuutila's algorithm ... O(n^2) union operations when building t... | removeEdgeFix_cost_le (with oracle cost); removeEdgeLit_cost_lower; oracle closure lower family; nuutila_work_le (machine work of the repaired oracle, E29) | R36, R37, X18 | E05, E12, E29 |
| COR-13 | 96 | INFORMAL | classified-informal | This could be substituted for Tarjan's algorithm as the reachability information obtained only provides an ... | rationale: performance judgement; correctness is oracle-parametric (R25) | R43 | - |
| COR-14 | 96 | PROVE | proved | running a O(m+n) topological search with early termination is considered an important optimization | covered by COR-11 (criterion + cost) | R17, R36 | - |
| COR-15 | 96 | CORRECT | proved-corrected | the reachability propagation in the decremental case is O(m+n) to traverse the predecessors and compute the... | removeEdgeFix_cost_le O(n*m+n^2); removeEdgeLit_cost_lower | R36, R37 | E05, E06 |
| COR-16 | 97 | INFORMAL | classified-informal | it can be worth checking reachability with a DFS before doing the computation, perhaps based on a fixed heu... | rationale: heuristic | R43 | - |
| COR-17 | 97 | INFORMAL | classified-informal | the complexity is mostly dependent on the cost of set union and intersection operations | rationale: the set-work counters (union, diff, closure, ufu, unm) and dynamic_time_tau (X12) make the dependence on set operations explicit | R43 | - |
| COR-18 | 97 | INFORMAL | classified-informal | dense graphs tend to have more and larger SCCs so in practice it will be very efficient in this context as ... | rationale: probabilistic/practical; see E17 for the deterministic monotonicity | R43 | E17 |
| COR-19 | 97 | COST | proved | adding an edge from a node which is reached by half of nodes to a node which reaches the other half ... req... | halves_family_delta_eq (exactly n^2/4 new/lost pairs); lower bound for explicit-set maintenance | R35 | - |
| COR-20 | 97 | COST | proved | The worst-case space complexity is O(n) for the Union-Find and SCC dictionary, while being O(n^2) for the r... | members_total_eq_n, reachStorage_le | R38 | - |
| COR-21 | 97 | INFORMAL | classified-informal | for dense graphs, matrices are of course preferred ... the proposed dictionary would be better ... to avoid... | rationale: engineering judgement | R43 | - |
| COR-22 | 97 | CORRECT | proved-corrected | The worst case storage and time complexity thereby occurs in a DAG where ... each node connects to every ot... | tournament_storage_eq; reachStorage_max_eq; loopless_reachStorage_max_eq | R38 | E16 |
| COR-23 | 97 | INFORMAL | classified-informal | The algorithm is less effective on nearly acyclic graphs ... performs best when SCCs are large or numerous | rationale: performance judgement | R43 | - |
| COR-24 | 97 | INFORMAL | classified-informal | sets or dictionaries might be implemented with hash tables or balanced trees yielding O(1) vs. O(log n) | rationale: the cost model abstracts the set implementation; dynamic_time_tau (X12) states the bound with a per-element set cost tau | R43 | - |
| COR-25 | 97 | PROVE | proved | A-bigcup S in B (S) ... A-bigcup S in B (A cap S) | diff_iUnion_eq_diff_iUnion_inter | R38 | - |
| COR-26 | 97 | COST | proved | maintaining the reverse reachability information ... insignificant additional time complexity ... worst cas... | revChanged_setReach_le, rev_deleteRoot, rops_le, addEdgeFix_rev_cost, removeEdgeFix_rev_cost (X13) | R38 | - |
| COR-27 | 98 | INFORMAL | classified-informal | any online algorithm should never be worse than linear ... for SCC maintenance or quadratic relative to the... | rationale: normative statement (see E18 on offline closure cost) | R43 | E18 |
| COR-28 | 98 | PROVE | proved | a complete DAG whose vertices are totally ordered and whose n(n-1)/2 edges all go from earlier to later ver... | dag_edgeCount_le, tournament_edgeCount_eq (note: reference preprint said n^2/2-1; fixed in published) | R13 | - |
| COR-29 | 98 | INFORMAL | classified-informal | in the context of decompilation ... the penalty of incremental construction would be a necessity ... averag... | rationale: context discussion | R43 | - |
| EXP-1 | 98 | EMPIRICAL | audited | carefully optimized Python 3 ... Intel i7-9750H ... optimized Nuutila implementation which supports self-lo... | audit/EMPIRICAL_AUDIT.md (implementation is iterative; self-loop support) | R08 | - |
| EXP-2 | 98 | EMPIRICAL | audited | The public Git repository contains the Python 3 implementation, including sccreach.py, the test.py benchmar... | audit/EMPIRICAL_AUDIT.md; implementation divergence E13 | R04, R08 | E12, E13, E27 |
| EXP-3 | 98 | EMPIRICAL | audited | sendmail (1,599 functions), smbd (799), and vsftpd (705) ... explorer.exe (11,703), kernel32.dll (2,533), a... | audit: counts in cfgs/ | R08 | E26 |
| EXP-4 | 99 | EMPIRICAL | audited | in all the cases, both algorithms outperform cumulative offline computation, the decremental was always slo... | audit: check against embedded tables | R08 | E24 |
| EXP-5 | 99 | EMPIRICAL | audited | incremental ... only about a constant a1 time slower than ... single offline ... deletion ... roughly a2 n ... | audit: fit on embedded tables (descriptive only) | R08 | - |
| EXP-6 | 99 | INFORMAL | classified-informal | realistic CFGs tended to perform more closely to the locality model ... constructed in a way that by the ti... | rationale: interpretation of measurements | R43 | - |
| CON-1 | 100 | INFORMAL | classified-informal | fully dynamic algorithms which can compute loop nesting forests for reducible and irreducible graphs are a ... | rationale: outlook | R43 | - |
| APA-1 | 102 | EXAMPLE | proved | A digraph and its corresponding SCC DAG with its SCCs and reachability shown | ExampleA.fig2_state_correct (decide) | R39 | - |
| APA-2 | 102 | EXAMPLE | proved-corrected | When the edge (5,3) is added, it creates a new SCC ... The digraph with edge (5, 3) added | ExampleA.fig3_addEdgeLit_eq (decide); fig3_edge_list_mismatch | R39 | E14 |
| APA-3 | 102 | CORRECT | proved | components 8, 9 and 10 are ignored since they do not reach component 4 | ExampleA.merge_test_is_reach_source | R39 | E15 |
| APA-4 | 102 | EXAMPLE | proved | The two components are collapsed into a new component and their reachability merged by a union operation. F... | ExampleA.add_trace (decide) | R39 | - |
| APA-5 | 103 | EXAMPLE | proved | The sub-graph and its corresponding SCC DAG with its SCC and reachability when edge (5, 3) is removed | ExampleA.fig4_subgraph_oracle_eq (decide) | R39 | - |
| APA-6 | 102 | CORRECT | proved-corrected | component 8, 9 and 10 are not in the sub-graph so as the SCCs are rebuilt all of them are included in the n... | ExampleA.after_delete_reach_eq (9 not reached from {5,6,7}) | R39 | E15 |
| APA-7 | 102 | CORRECT | proved-corrected | Then the SCCs which reach the target as well as all SCCs the target reaches is computed in a single topolog... | ExampleA.removeEdgeLit_stale (literal fails on this example); removeEdgeFix_eq_offline | R24, R39 | E02, E03, E12 |
| APB-1 | 103 | INFORMAL | classified-informal | the time complexity for processing a batch of edges must have the same worst case as the non-batching dynam... | rationale: design goal; proved for both batches: DecRunBC.cost_le (b(n+3)+O(nm+n^2)) and, for the repaired incremental batch (E28), IncRunBC.cost_le (b(3n+7)+O(nm+n^2)); the offline recomputation costs O(nm) (offline_cost_le) | R43, X18, X19 | - |
| APB-2 | 104 | PROVE | proved | In the incremental context, self-loops and edge additions which are already within the same component shoul... | batchInsert_filter_sound | R40 | - |
| APB-3 | 104 | INFORMAL | classified-informal | if this filtering yields only a single edge then it should be processed with the non-batching algorithm | rationale: engineering choice (correct by A1/A2 theorems; the single-pair case of the repaired batch is IncRunB.single, correct by IncRunB.correct) | R43, X19 | - |
| APB-4 | 104 | CORRECT | proved | In the decremental context, self-loops should be filtered out and optionally traversal reachability checks ... | batchDelete_filter_sound_post_batch; batchDelete_perEdge_filter_unsound | R41 | E20, E22 |
| APB-5 | 104 | INFORMAL | classified-informal | Nuutila's algorithm will need to be applied regardless in all situations with batching but in different ways | rationale: design statement | R43 | - |
| APB-6 | 104 | PROVE | proved | The first method for the incremental context simply uses Nuutila to recompute the SCCs and reachability for... | condensation_insert_commutes (SCCs and reach); repaired algorithm: IncRunB.correct (fullrebuild=True and the subgnodes variant), IncRunBC.cost_le | R40, X19 | E28 |
| APB-7 | 104 | PROVE | proved | The second method uses Nuutila on the subgraph induced only by the filtered added edges and any components ... | batchInsert_merge_local; repaired algorithm: IncRunB.correct (fullrebuild=True and the subgnodes variant), IncRunBC.cost_le | R40, X19 | E28 |
| APB-8 | 104 | PROVE | proved | For the decremental case, the first method ... having SCCs collapsed except the ones which are being decomp... | batchDelete_untouched_scc_stays_strong | R41 | - |
| APB-9 | 104 | PROVE | proved | The second method only uses Nuutila for the components to be decomposed, and then re-merges the resulting c... | batchDelete_local_and_lostSet lemmas (full batch algorithm optional X04) | R41 | - |
| APB-10 | 104 | PROVE | proved | the detection of merging components via reachability is possible only if the reachability information is co... | stale_reach_misses_merge (counterexample) | R40 | - |
| APB-11 | 104 | INFORMAL | classified-informal | One strategy could be to process the edges ... in sub-batches ... would lead to a worst case time complexit... | rationale: strategy not specified precisely | R43 | - |
| APB-12 | 104 | INFORMAL | classified-informal | a reasonable threshold being a constant factor for the edge insertion case and a factor of n for the edge d... | rationale: tuning heuristic | R43 | - |
| APB-13 | 104 | CORRECT | proved | filtering out additions and deletions of identical edges, followed by dividing it into separate sets of edg... | batch_netting_valid; batch_netting_invalid_counterexample | R41 | E21 |
| APC-1 | 105 | EMPIRICAL | audited | random connectivity maintained graphs with 10-200 nodes by adding n^2/2 random edges ... delete those same ... | audit: generator semantics in graph.py | R08 | E25 |
| APC-2 | 105 | PROVE | proved | This number of edges guarantees at least one non-trivial SCC will be present | many_edges_has_nontrivial (> n(n-1)/2 distinct edges) | R42 | E25 |
| APC-3 | 105 | PROVE | proved | Then we delete those same edges in the reverse order to maintain connectivity | reverse_deletion_prefix_rooted | R42 | - |
| APC-4 | 105 | INFORMAL | classified-informal | eventually a single large component will emerge ... a better method is to use an out-degree and locality pa... | rationale: experiment design | R43 | - |
| APC-5 | 106 | DEF | proved | A graph is said to be connected if there exists one or more nodes which can reach every other node | Rooted (flow-graph connectivity) | R42 | - |
| APC-6 | 106 | INFORMAL | classified-informal | maintaining connectivity of the graph skews the randomness towards nodes which became part of the graph ear... | rationale: sampling bias discussion | R43 | - |
| IMP-1 | - | PROVE | proved | fully dynamic algorithm that simultaneously maintains SCCs and reachability | Dynamic.run_inv (any finite insert/delete sequence from the empty graph keeps Inv; every query correct) | R30 | - |
| IMP-2 | 94 | PROVE | proved | remove some v from P ... any of | results independent of the choice function and root choice (semantic determinism) | R30 | - |
| IMP-3 | 98 | EMPIRICAL | audited | The public Git repository contains the Python 3 implementation | differential test of sccreach.py vs offline (R04); optional Lean port X01-X04 | R04, R08 | E13, E27 |
| INT-14 | 89 | DEF | proved | we say the current number of vertices and edges after any update are \|V\|=n and \|E\|=m respectively | Digraph.n, Digraph.m (cost-model size parameters) | R12, R32 | - |
| INT-15 | 89 | COST | proved | Our focus is on deterministic algorithms that provide exact reachability information and constant-time O(1)... | queryReach_cost_const (with the corrected union-find, E07) | R33 | E07 |
| INT-16 | 89 | INFORMAL | classified-informal | in the usual contexts where SCCs are computed, these graphs are often control-flow graphs (CFGs) and tend t... | rationale: empirical characterization of CFGs | R43 | - |
| INT-17 | 89 | INFORMAL | classified-informal | The algorithm uses union-find structures to efficiently merge SCCs during edge insertions and recomputes co... | rationale: summary of the algorithms; covered by A1-*/A2-* | R43 | - |
| REL-17 | 90 | CITED | audited | This algorithm uses two interleaved traversals of the graph to identify components as well as a representat... | audit/CITATION_AUDIT.md | R07 | - |
| REL-18 | 90 | CITED | audited | The first algorithm does not store component root nodes, while the second one stores only possible root nod... | audit/CITATION_AUDIT.md | R07 | - |
| REL-19 | 90 | CITED | audited | The primary difference is that Purdom's algorithm computes the SCCs in advance and did not make use of a st... | audit/CITATION_AUDIT.md | R07 | - |
| REL-20 | 90 | CITED | audited | This was improving on the previous best known decremental time of O(m sqrt{n}) | audit/CITATION_AUDIT.md | R07 | - |
| REL-21 | 91 | CITED | audited | However, edge addition still requires a BFS recomputation starting from the target vertex ... ES-trees will... | audit/CITATION_AUDIT.md | R07 | - |
| REL-22 | 91 | INFORMAL | classified-informal | an ideal algorithm could likely look at the exact changes that occurred to the DFS-tree to recompute SCCs v... | rationale: speculation about an alternative design | R43 | - |
| REL-23 | 91 | INFORMAL | classified-informal | Thus the fact that SCCs can significantly reduce the amount of storage needed to make reachability queries ... | rationale: motivation; the precise storage statement is COR-20 | R43 | - |
| ALG-21 | 92 | PROVE | proved | This operation, referred to as unmerge, will require as input a complete disjoint set, and will effectively... | unmerge_complete_class (precondition) and unmerge_singletons | R31 | E07 |
| ALG-22 | 92 | INFORMAL | classified-informal | Obviously, this improves the time complexity of the incremental case at the expense of the decremental one | rationale: design judgement | R43 | - |
| ALG-23 | 93 | PROVE | proved | Successor reachability information is maintained only as this is sufficient for any query regarding any edg... | reach_query_complete (every pair query is decided by reach) | R14 | E09 |
| ALG-24 | 93 | PROVE | proved | before removal, reachability must be constructed for all nodes which reach the target node to make sure the... | deleteReach_recompute_sound (R17); subtractive propagation in R28 | R17, R28 | - |
| COR-30 | 96 | COST | proved | Nuutila's algorithm with a single SCC has the same complexity but it cannot terminate early | intactCheck_cost_le vs nuutila cost (R32 model) | R36 | - |
| COR-31 | 97 | INFORMAL | classified-informal | In fact, as far as the SCCs are concerned, the incremental algorithm is reasonably efficient, as we perform... | rationale: performance judgement; the exact bound is COR-9 | R43 | - |
| COR-32 | 97 | INFORMAL | classified-informal | The classical algorithms and the proposed algorithm are generally intended for sparse graphs | rationale: usage statement | R43 | - |
| EXP-7 | 98 | EMPIRICAL | audited | The results exactly confirm the suspicion that if the graphs have a lot of non-trivial components or large ... | audit/EMPIRICAL_AUDIT.md | R08 | - |
| EXP-8 | 98 | EMPIRICAL | audited | IDA provides IDC scripting and can export function flow graphs in textual Graph Description Language (GDL) ... | audit/EMPIRICAL_AUDIT.md (rerun instructions and sanitized corpus) | R08 | E26 |
| CON-2 | 100 | INFORMAL | classified-informal | although worst-case bounds are known for such an algorithm, there is more to be done to make this practical... | rationale: outlook | R43 | - |
| CON-3 | 100 | INFORMAL | classified-informal | both strong connectivity and reachability are used to lower the complexity and assist with computing the other | rationale: claim of mutual assistance; the precise statements are ALG-8 and ALG-12 | R43 | - |
| APB-14 | 103 | INFORMAL | classified-informal | multiple edges which all come from a single source node or go to a single target node ... However, we consi... | rationale: scope remark | R43 | - |
| APB-15 | 104 | INFORMAL | classified-informal | there are cases where the proposed batching algorithms would perform slower than the non-batching algorithm... | rationale: performance judgement | R43 | - |
| APB-16 | 104 | INFORMAL | classified-informal | the algorithm as written is very easily adapted to the batching setting | rationale: ease-of-adaptation judgement; the precise statements are APB-8 and APB-9 | R43 | - |
| APC-7 | 105 | INFORMAL | classified-informal | large loops can and do occur in real programs ... So instead we opt for testing with both methods | rationale: experimental design remark | R43 | - |
| A2-8 | 95 | PROVE | proved | xc <- lp.find(x); yc <- lp.find(y) | removeEdgeLit_find_lines (component lookup agrees with the SCC partition under the invariant) | R23, R27 | - |
