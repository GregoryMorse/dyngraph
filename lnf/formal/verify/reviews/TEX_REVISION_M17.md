# M17 manuscript revisions (applied 2026-11-14, user approval U4; closure handoff batches 2-3)

Pre-edit copies: `lnf_paper/private_history/pre_m17_20261114/` (sha256 irred 8c894eab..., red 6406b59b...). Both PDFs rebuild with latexmk with no overfull boxes and no oversized floats (only the pre-existing lmr/scit font substitutions). Algorithm 4 was inspected on PDF pages 15-16 (lines 1-22 and 23-47). Row decisions: `M17_decisions.json`. FIXES I23-I26, R7.

```diff
--- lnf_paper/private_history/pre_m17_20261114/irreducibleloopnestingforest.tex	2026-11-14 00:46:34.634519200 +0100
+++ lnf_paper/irreducibleloopnestingforest.tex	2026-11-14 00:41:30.144247600 +0100
@@ -357,7 +357,7 @@
 reachability only---proved by Theorem~\ref{thm:backend}, and
 additionally checked per adopting operation, as a hard
 failure, by the repair-pass probe
-(\path{lnf_audit/probe_repair_pass.py}, invoked by the artifact
+(\path{lnf/audit/probe_repair_pass.py}, invoked by the artifact
 runner). It is \emph{not} implied by jungle
 validity plus D3$'$: the backend's graph search re-discovers, and drags
 into the repaired region, exactly the window vertices reachable from
@@ -431,7 +431,7 @@
 \end{lemma}
 \begin{proof}
 By inspection of the named routines. (E1): only
-$\Fn{dfs\_tree.add\_edge}$/$\Fn{add\_edge\_first}$/%
+the $\Fn{dfs\_tree.add\_edge}$, $\Fn{add\_edge\_first}$ and
 $\Fn{add\_edge\_after}$ calls create tree edges. A graph-search
 adoption installs and realizes simultaneously at the currently
 visited vertex. Two installations precede their realizations: the
@@ -655,7 +655,7 @@
 with the headers and types, on every graph we compared---all labeled
 digraphs on up to four vertices, self edges and multi-source states
 included, and $50{,}000$ seeded random digraphs for each $n=5,\dots,8$
-(\path{lnf_audit/check_wei_collapse.py}, a direct transcription of this
+(\path{lnf/audit/check_wei_collapse.py}, a direct transcription of this
 definition sharing no code with either algorithm). This agreement, which
 we check but do not prove, is what makes Wei et al.'s algorithm usable as
 an executable oracle. Laminarity of
@@ -866,7 +866,7 @@
 ($4{,}164$ graphs, multi-source states included; self edges are never
 read by the closure and affect neither side), together with a
 five-vertex witness exercising the absorb branch of the re-examination
-clause (\path{lnf_audit/probe_body_identity.py}, invoked by the
+clause (\path{lnf/audit/probe_body_identity.py}, invoked by the
 artifact runner); a previous revision's phrasing of
 Definition~\ref{def:collapse} omitted that branch, which this revision
 corrects. The identity makes update localization a fixed-point
@@ -1110,6 +1110,18 @@
       \State $\Id{wl}_w \gets \{z\in\Id{pred}(w) : (z,w)\text{ back},\, z\neq w\}$;
         retype $w$ from $\Id{wl}_w$, adjusting counts; drop $\Id{loopEntries}[w]$
     \EndFor
+    \Statex \emph{(Phases~3--4 follow in Algorithm~\ref{alg:reparent}, continued.)}
+    \algstore{reparent}
+  \end{algorithmic}
+\end{algorithm}
+
+\begin{algorithm}[tp]
+  \addtocounter{algorithm}{-1}
+  \caption{\Fn{reparentIrreducibles} (continued): Phases~3--4, re-collapse and
+  stale-pointer normalization. Line numbers continue from Phases~1--2.}
+  \label{alg:reparent4}
+  \begin{algorithmic}[1]
+    \algrestore{reparent}
     \State \Comment{Phase 3: re-collapse candidates bottom-up (reverse preorder)}
     \State $\Id{loopBody},\Id{corrected} \gets \varnothing,\varnothing$
     \ForAll{$w$ with $\Id{wl}_w$ computed, in reverse preorder}
@@ -1719,7 +1731,7 @@
 \end{proof}
 
 The theorem's closed forms are machine-checked alongside the insertion
-ones (\path{lnf_audit/probe_body_identity.py}): every non-tree
+ones (\path{lnf/audit/probe_body_identity.py}): every non-tree
 deletion from the maintained state of every self-loop-free labeled
 digraph on $n=3$, and of seeded samples at $n=4$ and $n=5$---$2{,}418$
 (graph, deletion) pairs ($1{,}383$ back, $416$ forward, $619$
@@ -2920,8 +2932,16 @@
 O\bigl(n^2 + m + (m+R_{\max})\,n\,R_{\max}\bigr)
 \;\subseteq\; O\bigl(n^2 + m + n^3m^2\bigr)
 \]
-time, where $R_{\max}$ bounds the stored record incidences during the
-operation ($R_{\max}\le nm$ by Proposition~\ref{prop:space}); for
+time, where $R_{\max}\ge1$ bounds the stored record incidences during the
+operation, including every transient record state the routines pass
+through. Such a bound is structural: every record a routine writes or
+inspects at a stage of the vertex set is an edge $(f,e)$ of the pre- or
+post-update graph, so $R_{\max}=R_s:=n(m+m')+1\le 2nm+n+1$ is
+admissible, with $m$ and $m'\le m+1$ the edge counts before and after
+the update (compare $R\le nm$ for a single exact state,
+Proposition~\ref{prop:space}). The positive convention $R_{\max}\ge1$
+keeps the bound meaningful when no record exists, including $m=0$.
+With $R_{\max}=R_s$ the bound is unconditional and closed-form; for
 $m\ge1$ the last term dominates and the bound reads $O(n^3m^2)$. (The
 multi-source model permits $m<n$, so we keep the additive terms
 rather than absorb them.) An update delegated to the reducible
@@ -2947,7 +2967,8 @@
 the Phase-4 sweeps are single-visit by $\Id{seen}$ resp.\ the direct
 scan. Per-phase accounting. The Phase-1 scan visits at most $n$
 vertices, each contributing its records once and, on a symptom, two
-tree paths of length $O(n)$: $O(n^2 + R_{\max})$. Phase~2 walks each
+tree paths of length $O(n)$; symptoms are charged to records, so the
+scan costs $O(n^2 + n\,R_{\max})$. Phase~2 walks each
 of at most $n$ candidates' chains once: $O(n^2)$. Phases~3--4 and the
 insertion closure claim or visit at most $n$ vertices each; a claim or
 visit inspects the vertex's predecessors and record entries---by
@@ -2991,7 +3012,7 @@
 \end{proof}
 
 The fallback is implemented and exercised, not merely stated: the
-artifact's fallback driver (\path{lnf_audit/probe_fallback.py},
+artifact's fallback driver (\path{lnf/audit/probe_fallback.py},
 invoked by the runner) replays every sequence of its reachable-model
 tiers through \emph{both} variants, checks each against the offline
 oracle after every operation, checks the two variants state-equal
@@ -3038,7 +3059,7 @@
 
 \paragraph{Measured rescan churn.}
 The family at $p=q=k$, by the driver
-\path{lnf_audit/probe_propagate_family.py}, with the record-examination
+\path{lnf/audit/probe_propagate_family.py}, with the record-examination
 counter (\texttt{propagate\_stats}) built into the implementation;
 post-update states oracle-verified:
 
@@ -3063,7 +3084,7 @@
 
 \paragraph{Measured record churn.}
 The family instantiated at $d=k$, by the driver
-\path{lnf_audit/probe_reentry_family.py}; every post-update state is
+\path{lnf/audit/probe_reentry_family.py}; every post-update state is
 oracle-verified:
 
 \begin{center}
@@ -3473,13 +3494,19 @@
 suite uses fixed seeds recorded in the drivers, drivers return exact
 operation counts, and the artifact (implementation, drivers,
 counterexample corpus, the frozen real-CFG sample manifest, and unedited
-run transcripts in \texttt{lnf\_audit/logs/}) accompanies the paper. ``Oracle'' below means the
+run transcripts in \texttt{lnf/audit/logs/}) accompanies the paper. ``Oracle'' below means the
 offline construction of Wei et al.~\cite{10.5555/2391451.2391464}, recomputed
 from scratch and compared for exact equality of headers, types, counts, and
-re-entry records after \emph{every} operation; structural invariants
+re-entry records after \emph{every} operation. Every replay and
+timing in this section exercises the artifact's implementation, whose
+drivers still run the earlier repair tail (Appendix~\ref{app:drivers});
+these are historical measurements of that implementation, not of the
+restructured listings, whose correctness rests on
+Section~\ref{sec:correctness} and the machine-checked development, and
+no timing is claimed for the restructured drivers. Structural invariants
 (I2--I4) are additionally machine-checked per operation, and the checkers
 are negative-tested by seeded corruption: the packaged driver
-\path{lnf_audit/negative_checks.py} applies ten distinct corruptions to a
+\path{lnf/audit/negative_checks.py} applies ten distinct corruptions to a
 verified state (count skew, records on non-irreducible headers and their
 absence on irreducible ones, retained empty records, non-descendant
 entries, internal entry predecessors, non-ancestor headers, reassigned
@@ -3550,9 +3577,9 @@
 vsftpd; sanitized topology-only copies are tracked in the source
 repository, and the artifact bundles the redistributable smbd/vsftpd
 subset). The sample universe is \emph{frozen}: the artifact ships a
-manifest (\texttt{lnf\_audit/samples/}) listing the exact eighty topology
+manifest (\texttt{lnf/audit/samples/}) listing the exact eighty topology
 files by SHA-256 hash in replay order, together with the unedited run
-transcript (\texttt{lnf\_audit/logs/}); the driver replays exactly these
+transcript (\texttt{lnf/audit/logs/}); the driver replays exactly these
 files and refuses to run on a partial corpus, so the experiment cannot
 silently resample over whatever files are present. Each CFG is replayed
 edge by edge in corpus order---unreachable fragments (exception paths and
@@ -3585,7 +3612,7 @@
 (x86-64, Windows~11, CPython~3.14, both pipelines pure Python, one
 warm-up pass before measurement), reported as means over the stated
 repetition counts (200 rounds for the ablation; twenty toggles per
-CFG above; the run transcript in \path{lnf_audit/logs/} records the
+CFG above; the run transcript in \path{lnf/audit/logs/} records the
 per-bucket raw totals). Both sides of every comparison run in the
 same process and interpreter, so the \emph{ratios} are the meaningful
 quantity; per-operation dispersion is dominated by graph-to-graph
--- lnf_paper/private_history/pre_m17_20261114/reducibleloopnestingforest.tex	2026-11-14 00:46:34.653102900 +0100
+++ lnf_paper/reducibleloopnestingforest.tex	2026-11-14 00:41:10.611485600 +0100
@@ -833,6 +833,9 @@
 \end{figure}
 
 The concrete reducible insertion routine is given in Algorithm~\ref{alg:addedgelnf}.
+On a rejected insertion the caller additionally restores the
+snapshotted DFS jungle and withdraws the edge. The read-only \emph{probe}
+variant is the same code path with the commit skipped.
 
 \begin{algorithm}[tbp]
   \centering
@@ -909,9 +912,7 @@
 \texttt{do\_inc\_reducible\_tarjan\_lnf}). The routine is \emph{atomic}: every
 \Const{IRREDUCIBLE} return occurs before the commit point and nothing outside
 the per-operation overlay has been written, so a rejected insertion leaves
-the maintained state unchanged (the caller additionally restores the
-snapshotted DFS jungle and withdraws the edge). The read-only \emph{probe}
-variant is the same code path with the commit skipped.}
+the maintained state unchanged.}
 \label{alg:addedgelnf}
 \end{algorithm}
 
@@ -2321,7 +2322,7 @@
   repetitions per edit; offline means $249$\,\textmu s, $1.06$, $4.69$,
   $20.2$\,ms at $n=100$--$6400$; per-edit means and standard deviations are
   printed by the driver and recorded in the packaged transcript
-  \texttt{lnf\_audit/logs/bench\_red\_local.log}). Ratios above
+  \texttt{lnf/audit/logs/bench\_red\_local.log}). Ratios above
   $1$ favor dynamic maintenance; the restructuring row is honest evidence
   of the non-change-bounded terms of Proposition~\ref{prop:work}.}
   \label{tab:local}
```
