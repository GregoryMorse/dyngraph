# M14 manuscript revisions (applied 2026-11-12, user approval U4)

Pre-edit copies: `lnf_paper/private_history/pre_fixes_20261112/` (sha256 irred 1f2382c0..., red d885a17d...). Both PDFs rebuild with latexmk (only the pre-existing lmr/scit font warnings). Row decisions: `M14_decisions.json`.

```diff
--- old/irreducibleloopnestingforest.tex	2026-07-18 15:09:12.786790600 +0200
+++ lnf_paper/irreducibleloopnestingforest.tex	2026-11-12 20:55:38.549938300 +0100
@@ -222,7 +222,7 @@
         (Section~\ref{subsec:canonicity}): an explicit four-vertex
         counterexample proving that the common-entry reduced forest is
         DFS-dependent even under full canonicalization, plus the measured
-        rate---54.8\% of irreducible-bearing random states ($8{,}457$ of
+        rate---54.7\% of irreducible-bearing random states ($8{,}457$ of
         $15{,}447$; $n\le 9$).
   \item \textbf{An exhaustive validation corpus built by isomorph-free CFG
         enumeration} (Section~\ref{sec:enum}): a vertex-augmentation
@@ -1112,8 +1112,9 @@
           \neg\Fn{isAncestor}(v,f)\} : e\in\mathrm{dom}(\Id{loopEntries}[v]),\,
           \Fn{isAncestor}(v,e)\}$
           \Comment{Lemma~\ref{lem:recid}'s closed form at the claimed vertex}
-        \ForAll{non-back predecessor pairs $(f,e)$ of $v$'s group ($e=v$ or
-          $e$ an entry of $v$'s records, $f\in\Id{pred}(e)$)}
+        \ForAll{non-back predecessor pairs $(f,e)$ of $v$'s group ($e=v$
+          and $f\in\Id{pred}(v)$, or $e$ an entry of $v$'s records and $f$
+          one of its stored sources $\Id{loopEntries}[v][e]$)}
           \State $v' \gets \Fn{findLoopHeadPartial}(f,w)$
             \Comment{lift the source to its current representative}
           \If{$\neg\Fn{isAncestor}(w,v')$}
@@ -1154,7 +1155,7 @@
         \EndFor
       \EndIf
       \State $\Id{seen} \gets \Id{seen}\cup\{v\}$
-      \ForAll{lifted predecessor groups $w$ of $v$}
+      \ForAll{non-back predecessors $w$ of $v$ and sources $w$ of $v$'s records}
         \If{$w$ is not an ancestor of $\Id{top}$ $\land\ w\neq\Id{top}
           \land w\notin\Id{seen}$} push $w$ \EndIf
       \EndFor
@@ -2942,8 +2943,11 @@
 the family above, inserting the one edge $(v_k,s_1)$ forces the backend to
 re-hang the source branch below $v_k$ (the edge would otherwise be a
 forward-cross violation), after which every $s_i$ lies inside every
-$T(h_\ell)$ and all $d\,k^2$ records are stale; the repair deletes them
-and the loops become reducible. Writing $\Delta R$ for the difference
+$T(h_\ell)$ and all $d\,k^2$ records are stale; the repair deletes them.
+(If the source branch hangs from the virtual root, the loops then become
+reducible; if it is reached from the entry by a real edge, $d+k$
+re-entry records remain and every loop stays irreducible. The
+$\Omega$ bounds below hold in both cases.) Writing $\Delta R$ for the difference
 between the record multisets before and after an update, any
 implementation that maintains $\mathcal{E}$ explicitly---ours
 does---performs $\Omega(|\Delta R|)$ work on such an update, which is
@@ -2963,7 +2967,8 @@
 
 \begin{proposition}[Conservative worst-case update
 bound]\label{prop:worst}
-Excluding the DFS backend's own repair, every update completes in
+Excluding the DFS backend's own repair, every update that runs the
+general routines below completes in
 \[
 O\bigl(n^2 + m + (m+R_{\max})\,n\,R_{\max}\bigr)
 \;\subseteq\; O\bigl(n^2 + m + n^3m^2\bigr)
@@ -2972,7 +2977,14 @@
 operation ($R_{\max}\le nm$ by Proposition~\ref{prop:space}); for
 $m\ge1$ the last term dominates and the bound reads $O(n^3m^2)$. (The
 multi-source model permits $m<n$, so we keep the additive terms
-rather than absorb them.) The
+rather than absorb them.) An update delegated to the reducible
+companion routines ($\Id{loopCounts}[\Const{IRREDUCIBLE}]=0$) costs
+instead the companion's worst case $O(m\,d^2 + n^2d^2 + n\log n)$, $d$
+the DFS-jungle depth~\cite{morse2026fullydynamicmaintenanceloop}; an
+attempt that the companion rejects and that then falls through to the
+general path pays the sum of the two bounds. The delegation is a
+performance choice, not a correctness requirement: the general
+routines are correct on every exact pre-state, irreducible or not. The
 bound is deliberately crude---the honest per-term decomposition
 follows below, and the measured behavior sits orders of magnitude
 under it---but it is finite and closed-form, which the decomposition
@@ -3300,8 +3312,11 @@
 purely reducible regions (no irreducible header in the forest subtree) are
 copied verbatim; and recursive SCC computation---faithful to Steensgaard's
 recursion---runs only inside outermost regions containing an irreducible
-header. Cost: $O(n)$ copy plus SCC work linear in the edges of
-irreducibility-containing regions per query. This is a per-query derivation,
+header. Cost: $O(n)$ copy plus, per query, SCC work linear in the edges
+of an irreducibility-containing region \emph{at each nesting level} of the
+recursion, since every level recomputes the components of the shrinking
+region; the total is at most the loop-nesting depth times the number of
+edges inside such regions. This is a per-query derivation,
 not maintained state; incrementalizing the region recursion is future work.
 
 \subsection{Sreedhar--Gao--Lee and refined Havlak: on-demand derivations}
@@ -3309,13 +3324,19 @@
 The SGL forest is obtained from the Steensgaard derivation via the
 Steensgaard-to-SGL conversion (dominator-level flattening plus reach-under
 recovery of reducible sub-loops); it takes the dominator tree as declared
-input and adds an $O(n)$ dominator-level sweep plus region reach-under work.
+input and adds a dominator-level sweep plus region reach-under work. The
+sweep is $O(n)$ when the end of each vertex's parent-chain climb is
+memoized in one pass in forest order (the climb end depends only on the
+parent); recomputing the climb for every vertex costs
+$\Theta(n\cdot\mathrm{depth})$ on nested two-entry irreducible loops.
 Havlak's refined forest is obtained by his preheader-splitting transformation
 followed by loop identification of the transformed graph; on reducible
 states the refinement provably only inserts preheaders (each landing in its
 target's enclosing loop as a \Const{NONHEADER}), and our replay of the
 original paper's split examples exposed a quirk worth recording: the
-refinement's \emph{trigger} is itself DFS-dependent---under the paper's
+refinement's \emph{trigger} is itself DFS-dependent on irreducible states
+(on reducible states it is a pure dominance property and therefore
+DFS-independent)---under the paper's
 second orientation the split condition does not fire at all, and the paper's
 second figure is the first orientation's split evaluated under the second.
 Both are on-demand reconstructions on irreducible states; we state this
@@ -3380,7 +3401,7 @@
 \begin{observation}[Measured rate]\label{obs:rate}
 Across the interleaved randomized suite ($n\le 9$; $24{,}910$ probed states
 of which $15{,}447$ contained an irreducible header), the canonical families
-of the two DFS orders differed in $8{,}457$ states: $54.8\%$ of
+of the two DFS orders differed in $8{,}457$ states: $54.7\%$ of
 irreducible-bearing states ($34.0\%$ of all states). The artifact's default
 tier (30 seeds $\times$ 200 steps) reproduces the effect at $49.5\%$
 ($1{,}523$ of $3{,}079$ irreducible-bearing states among $5{,}250$ probed);
--- old/reducibleloopnestingforest.tex	2026-10-26 21:56:18.043680400 +0100
+++ lnf_paper/reducibleloopnestingforest.tex	2026-11-12 20:54:05.390390400 +0100
@@ -285,11 +285,14 @@
 
 $J$-reducibility is a property of the graph--jungle \emph{pair}, and on
 multi-source states genuinely so: no canonical jungle exists. Consider a
-two-cycle $\{a,b\}$ in an unreachable component with external predecessors
-of both $a$ and $b$ elsewhere in the unreachable region. Adopted at $a$ the
-cycle has a single entry and is reducible; adopted at $b$ likewise; but each
-choice classifies a different edge as the back edge, and a third entry
-component pointing at both makes one choice reducible and the other not.
+two-cycle $\{a,b\}$ in an unreachable component and one external
+predecessor $u\to a$ elsewhere in the unreachable region. Adopted at $a$
+the cycle has header $a$, back edge $(b,a)$ and the single entry $a$, so
+the collapse accepts; adopted at $b$ the header is $b$, the back edge is
+$(a,b)$, and the external edge $(u,a)$ enters the non-header member $a$,
+so the collapse rejects. (A single external vertex with edges into
+\emph{both} $a$ and $b$ gives no such example: it enters the non-header
+member under either choice, and both choices reject.)
 Which vertex the jungle adopts depends on the order in which edges arrived,
 so the maintained object is the loop forest of the current graph
 \emph{relative to the maintained jungle}, and the offline oracle used in all
@@ -1655,7 +1658,11 @@
 header $h$---candidate or not---carries a loop (body, header assignment,
 type) agreeing with the one $\mathcal{C}'$ forms at $h$ up to members
 whose only return to $h$ inside $T(h)$ is sustained by the updated edge
-itself, in the sense of Lemma~\ref{lem:affected}(ii); every candidate
+itself, in the sense of Lemma~\ref{lem:affected}(ii)---after an insertion
+such members may be missing but no member is extra, after a deletion they
+may be retained but no member is missing; the repair alone does \emph{not}
+make each candidate's family exact (a five-vertex tree-edge deletion
+retains such a member at a processed candidate); every candidate
 additionally satisfies R2 (dominance, ancestry, interval nesting) and R3
 (types and counts) exactly against the oracle $\mathcal{C}'$, and every
 non-candidate retains these verbatim from before the operation.
@@ -1913,8 +1920,9 @@
 contribution---memberships the deleted edge alone sustained, which by
 laminarity live on the chain of loops containing both endpoints. The
 seed-based recomputation above then runs for the deleted edge itself,
-starting at the innermost such loop and ascending, exactly the missing
-contributions of Lemma~\ref{lem:repair}(b). Loops disjoint from the re-hung
+starting at the innermost such loop and ascending, and removes exactly the
+memberships the repair retained beyond $\mathcal{C}'$ (a deletion repair
+never misses a member; Lemma~\ref{lem:repair}(b)). Loops disjoint from the re-hung
 region and from the affected chain retain their seeds, representatives, and
 closures, hence their bodies, unchanged.
 \end{proof}
@@ -1926,7 +1934,8 @@
 header chain(s) of the updated edge's endpoints, and (ii) for tree-edge
 updates, vertices of the re-hung DFST region, headers on the ancestor chains
 of its re-attachment points, and members of loops whose headers lie on moved
-vertices' header chains (the affected set of Algorithm~\ref{alg:rehang}).
+vertices' header chains (the affected set of Algorithm~\ref{alg:rehang}) or
+on the re-attachment chains.
 Vertices outside these sets keep both their loop type and their immediate
 header.
 \end{proposition}
```

## M14b (2026-11-13): structural restructuring of the irreducible manuscript

Applied under U4 (pre-edit copy: `lnf_paper/private_history/pre_fixes_20261112/irreducibleloopnestingforest.pre_M14b.tex`).

- I1: `alg:unpropagate` loses its `evict` variant; Phase 4 deletion of `alg:reparent` loses the eviction loop; `thm:r5` (ii) says the lift is pointer-only and gives the no-op argument; title now "stale-pointer exactness".
- I4/I13: Phase 1 adds the ancestors-or-self of `top` (tree deletion: the locus; insertion: `y` and its ancestors); the dispatch tail, the `B(h)` scan, the record filter and the resumption are deleted from `alg:inc-driver`/`alg:dec-driver`; `thm:covdel`, `thm:r1cov` text and the figure/table no longer mention a tail.
- I14/I15: `alg:dec-driver` walks once (`unpropagateIrreducible(H[y],y,x)`), takes the affected stages `aff` (chain from the stop point up; for a back edge `y` and its chain) and calls `reparentIrreducibles` with them (Phase 1 `all := aff`, Phase 4 seed `{x}`, push guard proper descendants of `top`). `thm:o5o6`'s proof is rewritten as a reduction to R3/R4 plus the cone argument.
- I16: `propagateIrreducible` gets the `one` flag; Phase 3 and the insertion claims use it; the full climb stays in the forward/cross walks. The records paragraph of `thm:o2o3` is adjusted (outer copies are written by the chain passes).
- `alg:loop-preds-actual-dec` and its prose removed (row dropped from the ledger).
- NOT done: I7 prose for `lem:normclimb`(i) (Lean proof is `liftAgrees_partial`); sharper `prop:worst` bound (optional step 5 of M14b).
- `app:drivers` now states that the artifact's code predates the restructuring.
