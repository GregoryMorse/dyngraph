> **SUPERSEDED (2026-10-25): the complete proof is `DFS_DELETION_PROOF.md`.** The deletion output equals an
> explicit oracle walk `W` (old tour with the subtree of `y` re-inserted as graph-DFS blocks), and one invariant
> ("the state is `W` up to `ts`") closes the induction. The partial invariants explored below (PC, I2a, COVER,
> ExitC, AN, NX, BUD, CPU, relocation-at-cursor, K1) are corollaries of it; the refuted claims recorded below
> stay refuted. Keep this file as history, and follow `DFS_DELETION_PROOF.md` Section 9 for the Lean plan.

# Deletion backend (`dfs.py` do_dec_remove_edge_dfs): proof architecture (2026-10-23)

Model: `LNF/Reducible/DfsDeletionSemantics.lean` (`dvisit`, `delInit`, `delRun`), stack machine
`DfsDeletionStack.lean`, tree well-formedness `DfsDeletionTree.lean` / `DfsDeletionWF.lean` (all proved).
Ghost fields `done` (exited vertices) and `lg` (stamp events) exist for proofs only.
Target: `FrameworkFacts E' J J' c0 c1` with `c0 = pre y`, `c1 = final ci1`, `E' = E \ {(x,y)}`
(then `Configuration.ofFramework`). The source paper has NO deletion correctness lemma.

## Oracle-validated facts (python probes in witnesses/dfs_deletion/, checked at every event)
Let `vc0` = initial `vc` = old subtree(y), `c0 = pre y`.
- S1  a tree frame never enters a visited child. (multi-pass driver occurs: ~400 of 6,000 deletions
      need 2 passes, so re-entry is blocked by `overlap`: a done vertex has `post < ci0`.)
- S2  a `vc` child met by a tree frame is the current trigger; the pending test only fires in tree
      frames; graph frames occur only inside the trigger's chain (stack = tree* graph*).
- S3  a relocation into an ACTIVE frame's list lands exactly at its cursor.
- K1  `ev >= ts` at every `locateNext` (`ev == ts` in 369 of 5,476 cases).
- I2a unvisited non-vc0 vertex with `pre >= c0` has `pre >= ts` (new clock never overtakes an
      unvisited old stamp). Counting proof: new events inject into old events at smaller positions.
- I5  at every STAMPED exit of u, each graph successor v is visited or has `pre v < c0`.
      This is the whole `inside` fact: new stamps are increasing, so v visited before u's exit.
- FALSE (do not try): active frames' old `post >= ts` (4,385 violations).

## Proof layers
L0 tree/bookkeeping (done: TWF, root notin vc; todo: vc∩vis=∅, ci0<=ts, lg/stamp uniqueness).
L1 freshness S1/S2 via done/overlap + disjoint lists (+ trigger never pulled).
L2 old-structure facts from the old Jungle (vc0 = subtree y, old validity, order of kids).
L3 counting/order preservation (I2a, K1).
L4 exit cover I5: graph frames (old geometry: non-vc0 successors of vc0 vertices have pre < c0);
   tree frames (old DFS validity + order preservation + trigger minimality for vc successors).
L5 FrameworkFacts (same_window by counting, outside facts, inside from I5, late_target), tree edges.
L6 termination/fuel (needs S1), driver passes, `delInit` setup facts, stack machine already done.

## Structural insights (2026-10-23, from traces `two_pass_trace.py`, `moment_invariants_probe.py`)
- Stack shape: tree frames above, graph frames only inside the trigger's chain (a graph frame starts
  only when a `vc` child is entered; tree lists hold no other `vc` vertex).
- Multi-pass: a pass ends with `vc` nonempty exactly when the chosen potential parent p lies ABOVE the
  pass root r (e.g. p = virtual root). The next pass root r' = lca(r, p) is a proper ancestor of r,
  never an already entered vertex: pass roots are always fresh (S1 holds for roots too). Ancestors
  above r are "virtually open"; they are entered for the first time by a later pass and their `pre`
  is not restamped (old pre < ci0), their `post` is stamped only while `ci1 = none`.
- Potential parent: for p in L (old later vertices, unvisited) `lev p = pre p + 1` (first child, the
  `v == p` branch); for p an ancestor of y it is after the active chain child (old post + 1).
  Tie-break labels never matter (a position holds exactly one event, so (ev) determines p).
- Proof idea for the `inside` fact (u not in vc0, v in vc0, edge u->v): candidates p of v are
  non-exited (I5 for done vertices is an invariant); minimal ev + K1 (`ev >= ts`) + `lev p < ts`
  for exited p (all kids exited) forces v into a chain entered before u exits. Edges inside vc0
  are covered by graph-frame loops (pull every unvisited vc successor); edges from vc0 to non-vc0
  land on vertices with old pre < c0 (old validity; every vertex between pre y and a vc0 vertex is
  in subtree y).
- Cleanest formulation found: the run = old tour (non-C events in old order) with C blocks inserted
  at trigger positions. Invariants to prove: prefix-closure of visited non-C vertices in old order,
  injection of new events into old positions (counting gives I2a), exit cover, positions of
  relocations. Consider proving on the explicit-stack machine (`MRun`) to make cursors explicit.
- Expected size: comparable to the insertion development (33 files / ~9.8k lines).
Status of L0: `DfsDeletionBook` (B0/Rel through dvisit) done; next: Legal (old structure) record,
`delInit` facts (vc = old subtree, x = pred y), then S1/PC/I2a.

## Termination / fuel analysis (2026-10-23, not yet proved)

- Proved: `dEnter_vc_len` (entering a pending vc vertex strictly shrinks vc), so graph-frame
  chains have depth <= |vc|.
- Tree frames are the hard case: the child test `overlap || in vc` has no visited check, and the
  live child list is indexed, so a removal before the cursor (relocating a trigger out of the frame's
  own list) shifts the index.  A fuel proof therefore needs: (a) a visited vertex never gains a new
  tree parent (relocation and pulls only move unvisited vc vertices; clearLoop only detaches),
  (b) a re-entry argument for kids shifted past the cursor (relocated t is unvisited, so any kid
  before the cursor that is skipped is not in vc), (c) then stack vertices are distinct, giving
  depth <= |vertices|.  Until (a)-(c) are proved, `dvisit c N` results are only meaningful under an
  explicit no-fuel-cut hypothesis; no theorem may claim complete deletion correctness.
- Next lemma: `visited_parent_stable` (pred of a vertex in vis is unchanged by dEnter/dExit/dCheck/
  childPre/locateNext except through clearLoop of its own parent frame).

## VP (visited-parent) invariant, oracle-validated 2026-10-23
`witnesses/dfs_deletion/vp_probe.py` (600 seeds, n<=9, 10176 checks, 0 violations): at every enter/exit
moment, every visited vertex that is not a pass root (of this or an earlier pass) and not the
vertex being entered has its tree parent either the virtual root or visited.  (The probe's
`VIOL_I2b_active_post_below_ts` count is the already-known false claim, not used.)  This is the
invariant to prove for `visited_parent_stable`: relocation/pull only move unvisited vc vertices
(`locateNext_trig`, `pullD_pred_other`), `clearLoop_pred_other` limits clearing to the entered
vertex's own kids, and entering a tree child needs its parent (the frame vertex) visited.

## FRESH (every entered vertex is unvisited), oracle-validated 2026-10-23
`witnesses/dfs_deletion/visited_reentry_probe.py` (800 seeds, n<=9, 3323 tree-frame pushes): zero
tree-frame children already visited.  Together with `dvisit_vp` (proved) this gives the fuel
bound: fresh entry => the stack vertices are distinct => fuel n > |unvisited| suffices.
Mechanism (to be proved): a removal before a frame's cursor only skips (shifts a later kid down),
never re-enters; an insertion before the cursor would re-enter the previous kid, but
`locateNext` inserts the trigger right after `rev[ev-1]`, the most recently stamped vertex
(the just-returned child, or the frame vertex itself), i.e. exactly AT the cursor.  So the
needed invariant is: for the running frame `u` with cursor `i`, every visited kid of `u` sits at
an index < i (cursor-prefix invariant), and a relocation target position equals the cursor.
This ties `rev (ts-1)` to the frame's last returned child: next lemma `rev_last_is_child`.

### CORRECTION to the FRESH mechanism above (2026-10-23, probes cp_probe.py / ov_probe.py)
The cursor-prefix claim CP is FALSE: 79 of 9530 checks had a visited kid at or after the cursor
(`cp_late_visited`).  Those kids are never re-entered because of a different invariant, EXO:
every visited, exited, non-vc vertex does NOT overlap the window [ci0, ci1] (9130 checks, 0
violations, `ov_probe.py`; late visited kids never overlap either).  Tree children are entered only
on `overlap || in vc`, and visited vertices are not in vc, so EXO gives FRESH for tree frames when
the child is not on the stack (stack vertices are tree ancestors; excluded by acyclicity).
EXO proof sketch: exit with post stamped sets post u = ts_old < ci0' ; ci0 is monotone; an exit
without a stamp has post u > ci1 and pre u > ci1 (entry after ci1 was fixed gets pre >= ts > ci1, an
unstamped entry has old pre < ci0 and is unexited-overlap-free).  Next lemma: `exo_exit` in Lean.
Do NOT use CP / rev_last_is_child (superseded).

### WE (unstamped exits happen only with an empty window), oracle-validated
`witnesses/dfs_deletion/we_probe.py`: 1356 unstamped exits (`post u > ci1`), all with `ci0 > ci1`
(window empty).  So the unstamped branch of EXO is trivial given WE; the EXO stamped branch is the
arithmetic above (`post w < ci0 <= ts`, B0.ci0le).  Lean obligations in order:
(1) `dExit_exo_stamped` (done, needs B0 only), (2) invariant WE: if `ci1 = some b` and `ci0 <= b`
then every active frame vertex has old post <= b (equivalently the unstamped test cannot fire),
(3) EXO through dEnter given `u` not in done (from childOK + EXO), (4) fuel bound.

### SECOND CORRECTION (we2_probe.py): EXO as stated is FALSE after unstamped exits
All 1356 unstamped exits leave the exited vertex OVERLAPPING the window afterwards
(`unstamped_exit_overlaps_after` = 1356/1356); the earlier ov_probe missed this because the checks
only ran at enters and stamped exits.  Consequently the WE premise of `dExit_exo`
(`leB (post u) ci1 = false -> overlap s u = false`) is FALSE for exactly those exits, so
`dExit_exo` (committed, conditional) cannot be discharged and EXO must be restricted to
STAMPED-exited vertices (post set in this run).  Unstamped-exited vertices are old ancestors of the
window; they are not re-entered for a different reason: they are earlier than their parent frame's
cursor (CP restricted to overlapping/unstamped kids), i.e. the cursor-prefix idea is needed after
all but only for unstamped-exited kids.  Revised obligations: (a) EXO_stamped (done_stamped
vertices: post written this run, hence post < ci0), (b) CP_unstamped: unstamped-exited kids of a
running tree frame sit before its cursor, (c) FRESH from (a)+(b)+VP, (d) fuel bound.
Oracle-test (b) before proving it.

### CPU (cursor prefix for unstamped-exited kids): oracle-validated (`cpu_probe.py`)
Of 9530 tree-frame cursor checks, 79 had a visited kid at/after the cursor; in every one the kid is
either on the stack or STAMPED-exited (post written this run) -- zero unstamped-exited kids at or
after the cursor (`VIOL_CPU_...` count 0).  So the revised obligations (a) EXO_stamped, (b) CPU are
both oracle-consistent; next Lean step is (a): define `Stamped s w := w in done and post written
this run (post w < ci0 at exit)` via the log (`(w,true) in lg`), prove EXO on that set.

### CPU proof analysis (not yet proved; 2026-10-23)
After ci1 is set, vc = [] and a tree child is entered iff it overlaps the window; unstamped-exited
vertices DO still overlap (we2_probe), so only the cursor position excludes them.  For frame u,
cursor i, list L: an unstamped-exited kid w at index >= i would need an insertion into L at an index
<= idx(w) after w's exit.  The only insertions are `locateNext` placements after `v = rev(ev-1)`:
 * ev = ts: v is the last stamped vertex, i.e. the just-returned stamped child (or u itself), so the
   insertion index equals the cursor (> idx(w), w unstamped hence not rev(ts-1));
 * ev > ts: v is an old, not yet restamped vertex (K1: ev >= ts), unvisited, so its index in L lies
   at/after the cursor (unvisited kids are after the cursor -- needs the converse prefix statement:
   every kid before the cursor is visited or non-overlapping/non-vc).
Obligations: K1 (ev >= ts), `rev (ts-1)` = last stamped, "kids before cursor are processed".  These
are the same moment-invariants listed as S1/S2/S3/K1; CPU is therefore not independent of them.

### PC statement pinned (pc_probe.py, 500 seeds, 5314 moments, 0 violations)
With `a` = old pre snapshot at delInit time, `c0` = pre y, `vc0` = initial vc: at every enter/exit
moment, for every visited w not in vc0 (w not the vertex being entered) and every z not in vc0 with
`c0 <= a z < a w`, z is visited.  Lean form: `PC a c0 vc0 s := forall w z, w in vis -> w notin vc0 ->
z notin vc0 -> c0 <= a z -> a z < a w -> z in vis` (entering vertex exempted in the step lemma).
I2a follows from PC + density (stamp ts is the next old event in the visited prefix).  This is the
statement to build the first Lean invariant on; its step needs: tree kids sorted by `a` (OldD.sorted
preserved by insAfter relocations of vc vertices only) and the order of the frame's kid cursor.

### PC reduced to an entry precondition (2026-10-23; pc_probe_all.py: also holds for the entering vertex)
PC is a pure STATE predicate `PC s := forall w z, w in vis -> not V0 w -> not V0 z -> c0 <= a z ->
a z < a w -> z in vis` (500 seeds, 5314 moments, the entering vertex included).  Only `dEnter` extends
`vis`, so PC reduces to the entry precondition EP(u): all non-V0 z with c0 <= a z < a u are visited
before u is entered.  Proved infrastructure it uses: NP/EQ/KV/QE (non-V0 parents and non-V0 kid
sublists are the old ones, `delInit_qe` starts them), SX, VP.  EP(u) argument: z is an old ancestor of u
(on the stack: parents are old by NP, hence visited by VP) or lies entirely before u inside an earlier
sibling's subtree at some stack level; earlier non-V0 siblings are complete (visited) or were skipped
as non-overlapping, and a skipped sibling's subtree stamps lie in [c0, ts), contradicting I2a.  So
PC <-> I2a are a JOINT induction with a loop-level completeness invariant for the frame
(non-V0 elements of `take i L` are complete-or-skipped), not two separate lemmas.  The late visited kids
seen in cp_probe are V0 vertices (relocated), irrelevant for the non-V0 filtered list (EQ).
Next Lean step: define `Complete`/`Skipped` and the frame invariant in `DfsDeletionPC.lean`.

### Correction: I2a does not imply PC (2026-10-23); accounting identity needed
I2a only says unvisited non-V0 z with a z >= c0 satisfy a z >= ts (ts is a lower bound of the unvisited
old pre values).  PC says the visited non-V0 set is an old-order prefix, i.e. every visited w has
a w < theta := min{a z : z non-V0 unvisited, a z >= c0}.  A visited w can have a w >= ts (the entering
vertex satisfies a w >= ts at entry by I2a), so I2a alone does not give PC.  The missing link is an
ACCOUNTING identity between ts and the old numbering: ts - c0 = (number of stamps issued) is the
number of old events in [c0, b y] (the V0 block, dense by OldD) that have been consumed plus the
stamps of visited non-V0 vertices.  Proposed invariant ACC: the stamps issued so far equal the
count of {pre,post events} of visited vertices that were stamped; with PC this pins theta and
gives I2a.  Design: define `issued s := ts - c0`, `cons s := |{w visited, stamped pre}| +
|{w : (w,true) in lg}|` (= lg.length, already tracked by B0.len!), so ACC is `B0.len` already; the
new content is relating lg.length to old-event counts below theta (density of the old numbering of
the non-V0 vertices in [c0, theta) plus the V0 block).  Next: formalize density in OldD
(`dense : every n in [a root, b root] is a or b of some vertex`) and prove count(events below theta) = ...

### No linear accounting identity (theta_probe2.py, 2026-10-23)
`theta - ts` (theta = min old pre of unvisited non-V0 vertices with a >= c0) is NOT a function of
(|vc|, active V0 frames, active non-V0 frames): residuals range over -1..5 with many combinations
(skipped regions between window pieces contribute).  So the earlier "ACC" equality idea is dead; only
the INEQUALITY theta >= ts (I2a) holds, plus PC separately.  The I2a step at a stamp needs `theta > ts`
exactly at exits (the exiting frame's old subtree has no unvisited non-V0 vertex starting at ts),
which is the frame-completeness fact: when a frame exits (cursor exhausted) every non-V0 old
descendant z of the frame vertex with a z <= ts' is visited-or-skipped-with-a z < ts.  Proof must be
the loop-level induction over frame kids, using UO/EQ/NP and old laminarity; no global counting.

### Frame invariants pinned by the oracle (fc_probe.py, i2b_probe.py; 500 seeds, n<=8)
 * FC-exit: at every STAMPED exit of a non-V0 frame u, every proper old descendant z of u (non-V0,
   a z >= c0) is already visited (1095 exits, 0 exceptions; the "beyond ci1" escape never occurs).
 * I2b (non-V0 only): every active (entered, not yet exited) non-V0 vertex w has old post b w >= ts
   (1728 checks, 0 violations).  The earlier I2b failures came from V0 vertices, which is expected.
 * Together with I2a (unvisited non-V0, a >= c0 => ts <= a z) and PC this is the joint family.
Proof shape (all inequality, no equality): a MATCHING/injection argument.  The stamps issued
[c0, ts) inject into (the V0 block events [c0, b y], at most one pre and one post stamp per V0
vertex) plus (events of visited non-V0 vertices, at most one pre and one post stamp each); by PC and
density the consumed non-V0 events are an initial segment of the old events above b y, so
ts <= theta' := first unconsumed old event.  I2a, I2b and the exit-step `theta > ts` all follow from
`ts <= theta'`.  Obligations: (1) define consumed/theta' via `Dense` and the event set; (2) the
injection count at enter/exit stamps (needs at most one stamp per event: FRESH-like, but only for
stamped vertices, which SX/log-uniqueness gives); (3) FC-exit from the kids loop + I2a (a skipped kid v
has a v > ci1, contradicting u's stamped exit b u <= ci1, or b v < ci0 so its subtree lies in [c0, ts)).

### Where the deletion proof is genuinely hard (2026-10-23, theta_probe3.py)
The naive stamp-budget bound `ts + 2|vc| + (active V0) <= theta` is FALSE (residuals -2..5), so I2a is
not inductive from stamp counting alone.  I2a's non-V0 stamp steps follow locally (a u > ts = a z puts z
before u, then PC for u); the V0 stamp step needs `theta > ts` at the moment a V0 vertex is entered,
i.e. that a pending V0 vertex is only entered while an unvisited non-V0 vertex does not start at `ts`.
That is exactly the trigger-minimality / earliest-visit-time content (K1: ev >= ts together with the
minimal (ev, p, pre v, v) tuple and relocation after rev[ev-1]).  So the deletion core theorem is:
  "relocation after rev[ev-1] with minimal ev keeps theta > ts when the relocated vertex is entered".
Next Lean statement to attempt: a lemma about `lev`/`potPar`/`locateNext` alone: for the chosen
tuple, `ev >= ts` and every unvisited non-V0 kid z of the chosen parent p with a z >= c0 and
a z <= pre-of-trigger-stamp has already been visited (so inserting t after rev[ev-1] does not jump
over an unvisited kid).  This uses lev's definition (max of kid posts), PC and FC-exit.

### Architecture for EP (2026-10-23): a CALL SPEC, not a global frame invariant
EP for a tree-frame entry of kid v is derived from the STATE invariant PC(s) plus a CALL POSTCONDITION of
the earlier kids' calls.  Define, for a non-V0 vertex v entered by `dvisit c n v s` returning `s'`:
  CS(v, s'): forall z, not V0 z -> Desc a b v z -> c0 <= a z -> leB (a z) s'.ci1 -> z in s'.vis.
(All old descendants of v inside the window end are visited when v's call returns; leB handles ci1=none.)
Proof of CS(v): induction through the frame loop of v: each non-V0 old kid v' of v is, by EQ, an element
of the live list; when the cursor passes it, either v' was entered (CS(v') by the inner induction, ci1
only shrinks after return so CS survives) or skipped as non-overlapping with a z' <= ... (skipped kid
subtree: a v' > ci1 contradicts the descendant bound, or b v' < ci0 puts its stamps in [c0, ts) so I2a
gives visited).  Needs: loop budget `c.bud` >= number of kids ever listed and fuel >= depth (explicit
termination premises, discharged later by the fuel bound), PC/I2a/I2b as state invariants, and the pass
root satisfying a r < c0 (r is a lca-ancestor of x; lemma about `lca` needed).
EP(v) then: z non-V0, c0 <= a z < a v unvisited => (z old ancestor of v: visited by VP chain, root cut by
a r < c0) or (z in subtree of an earlier kid v' of some stack frame: CS(v') for that frame's earlier kids,
a z < a v <= ci1 since v overlaps).  Unstamped exits of earlier kids cannot coexist with a later
overlapping kid (b v' > ci1 >= a v > b v' contradiction).

### BUD: the right accounting inequality (2026-10-23)
Write ts = c0 + nlog + vlog (B0.len), nlog / vlog = log entries of non-V0 / V0 vertices, and
2|V0| = b y - c0 + 1 (block density).  The V0-stamp step of I2a needs theta > ts exactly when a V0 vertex
is entered, i.e. while vlog < 2|V0|.  Rewriting, `ts < theta` for such moments follows from
        BUD:  nlog <= theta - (b y + 1)      (non-V0 stamps issued <= old non-V0 events below theta)
because ts = c0 + nlog + vlog <= c0 + (theta - b y - 1) + vlog = theta - 2|V0| + vlog < theta when
vlog < 2|V0|.  BUD itself is the matching: every non-V0 log entry maps injectively to an old event of a
visited non-V0 vertex, and by PC all visited non-V0 a w < theta, and an exited-stamped w has b w < theta
(FC-exit + PC + laminarity).  Injectivity = uniqueness of log entries = FRESH for stamped vertices (SX gives
that a stamped-exited vertex cannot overlap again, hence is not re-entered; an unstamped-exit vertex has
pre < ci0 after exit, so a re-entry is unstamped).  So the proof is a single JOINT induction of
PC, FC-exit, BUD (=> I2a, I2b), log-uniqueness, with `locateNext` only needed to show a V0 vertex is
entered while vlog < 2|V0| (true: vlog < 2|V0| as long as vc nonempty or an unexited V0 frame exists).

BUD oracle check (`bud_probe.py`, 400 seeds, n<=8, 1675 moments with an unvisited non-V0 vertex): no
violation of `nlog <= theta - (b y + 1)`.  (`by` = max old post over V0.)  Safe to state in Lean.

### RELOC-AT-CURSOR (reloc_probe.py + reloc_snippet.txt; 4000 seeds, n<=10)
Whenever `locateNextTrigger` chooses an ACTIVE tree-frame parent p (26 samples; sparse because most
chosen parents are unvisited or exited), v = rev[ev-1] is in p's live list and the insertion index
(index(v)+1) EQUALS the frame's iterator cursor: 26/26 at the cursor, none before or after.  This is the
position lemma the CS/PC joint induction needs; it should be proved from K1 and "rev[ts-1] = last
stamped = the child that just returned" (v = the just-returned stamped kid of p).  Sample size is small:
generate more with denser graphs before relying on it for the exact Lean statement.
Denser run (`reloc_probe_dense.py`, 3000 seeds, n<=12, edges n..6n): 53/53 relocations into an active
tree frame land exactly at the cursor (v in list, index(v)+1 == cursor).  Combined 79/79.

### SIMPLIFICATION (2026-10-23): I2a as a consequence of log-uniqueness + ranges + PC (no locateNext needed)
Keep as joint STATE invariants only: LGU (`lg.Nodup`: every stamp event is logged once), LR (each non-V0
log event lies strictly above `by` and below every unvisited non-V0 old pre; V0 log events lie in the
block [c0, by]), PC, SX, FCS (stamped-exited non-V0 w => all proper non-V0 old descendants z with
a z >= c0 visited).  Events: (w,false) -> a w, (w,true) -> b w; with `a v <> b w` for v <> w (add as a
legal-old-state field next to `Dense`) the event map is injective on a Nodup log.  Pigeonhole (Nodup list
of Nat inside an interval has length <= interval size; prove by induction, no Mathlib):
   nlog <= a z - by - 1  (any unvisited non-V0 z, a z >= c0)   and   vlog <= by - c0 + 1,
hence ts = c0 + nlog + vlog <= a z  (I2a)  at EVERY state, including right after V0 entries.
No separate BUD preservation, no locateNext lemma for I2a.  LGU needs FRESH for stamped entries:
unvisited vc vertices (vcvis), stamped-exited vertices (SX: no overlap), and active vertices (a
ghost ACTIVE stack list threaded through the induction + `pred` of a visited vertex is stable, so a kid
of the current frame cannot be an active ancestor).  The locateNext POSITION lemma (insertion at the
cursor) is then used only for the loop-completeness (CS) part: no non-V0 kid skipped by an index shift.

### LGU from FRESH-all (2026-10-23)
Log-uniqueness reduces to FRESH(all): every entered vertex is outside `vis` at entry (oracle: 3323/3323 tree
pushes fresh).  Then `vis` is nodup, (u,false) is new because B0.preVis puts logged vertices in `vis`, and
(u,true) is new because u is first exited by its own call (inner calls exit fresh vertices, hence not u):
needs the Rel-style fact "done grows only by vertices that were outside `vis` at call start".  FRESH-all
itself: stamped-exited kids fail the child test (SX), pending vc kids are unvisited (vcvis); the two hard
cases are UNSTAMPED-exited kids (they still overlap, so only the cursor position excludes them: CPU) and
ACTIVE kids (cycle: needs a ghost active list + stable parents).  Both need the position lemma
(relocation at the cursor) and K1.  So FRESH-all / CPU is the single hardest remaining lemma; everything
else (I2a by pigeonhole, LGU, fuel bound, DelFinal discharge) follows from it plus PC/FC.

### Relocation target is never an OUTER active frame (reloc2_probe.py, 1500 seeds, n<=10)
Of 180 relocations: 172 choose a parent p that is not active (unvisited or exited), 8 choose p = the TOP
frame (the one executing the dCheck), 0 choose a deeper active frame.  So the cursor/position lemma only
concerns the innermost frame whose cursor (loop index i+1) is local to `dloopF`; no ghost cursor list for
outer frames is needed.  Also v = rev[ev-1] equals the top frame vertex in 86/180 cases.  Needed Lean
facts: (a) p is not an active non-top frame (stack path vertices have pred = the next frame; a path
vertex has no earlier-than-ts earliest visit time => minimality of the chosen tuple), (b) for p = top the
anchor v is the child that just returned (rev(ts-1) by RV) or the frame vertex, giving index >= cursor,
(c) relocation into an exited/unvisited p is harmless for the current pass (t stays in vc; a later pass
root reaches it).  (a) is the new obligation replacing "ghost cursor stack".

### Obligation (a) strengthened: active NON-top frames have no graph edge into pending vc (reloc3_probe.py)
At every relocation (locateNext), 20000 seeds n<=14, 3062 relocations, 600 with stack depth >= 2: ZERO
active non-top frames f have a graph predecessor edge f -> w with w in vc (so no such f is even a candidate
parent); the top frame had such an edge in 175 cases.  So obligation (a) is not a lev/minimality comparison
but a stack invariant AN: "for every active frame below the top, succ[f] cap vc = empty" (vc pending set at
dCheck time).  Likely proof: a pending vc vertex w with an active non-top pred f would have been the
minimal candidate (ev <= lev f) at the previous relocation and been entered through f before the stack
descended; needs the ghost active list.  NOT yet proved; probe only.

### AN refinement (reloc3_probe.py, 8000 seeds n<=12): graph frames never lie below the top at a relocation
1060 relocations, 231 active non-top frames: ZERO are graph frames (in_vc), ZERO have a graph edge into vc.
So the frame-extension step of AN splits: (AN1) at a relocation (dCheck with trig == returned child) every
non-top active frame is a TREE frame (graph frames only live inside the trigger's call, and the trigger has
returned); (AN2) active tree frames f have gsucc f cap vc = empty.  Neither is proved.  Established in Lean:
vc only shrinks (DfsDeletionVcMono.lean), so AN2 is preserved once true; the clearing loop leaves keepAlt
(DfsDeletionClear.lean).  Next: oracle-test AN2 at ENTRY of a tree frame (when is f -> w in vc excluded?).

### AN2 is NOT an entry invariant (an2_probe.py, 8000 seeds n<=12)
Of 27599 tree-frame entries, 3293 have a graph successor in vc at entry (all of them pending, i.e. unvisited).
So AN2 ("active tree frames have no graph edge into vc") cannot be established at entry; it must come from the
trigger/minimality argument: a tree frame f with a pending vc successor w cannot still be on the stack when a
relocation happens below it (otherwise w, with parent candidate f, would have the minimal key).  This is the
core DFS-correctness content, not a bookkeeping invariant; do not expect a cheap proof.  AN stays open.

### AN is a relocation-moment property, not a stack invariant (an2b_probe.py, 8000 seeds n<=12)
At frame ENTRY, non-top frames with a pending vc successor are common (18118 of 49558 non-top frame
observations; 6426 of those tree frames).  At RELOCATION moments (dCheck with trig == returned child) the count
is 0 of 231.  So AN cannot be proved by maintaining a ghost stack invariant through dvisit; it must be derived
at the relocation moment from what "the trigger just returned" means (the trigger subtree has consumed every
vc vertex whose earliest potential parent lies at or below the current path).  Plan: prove AN-at-relocation
from (i) the minimal-tuple property of the previous locateNext and (ii) the DFS closure of the trigger
subtree.  Both are statements about the SAME call, so they belong in the call spec CS of dvisit.

### Anchor-in-list: naive stamp/rev consistency is REFUTED (rvc_probe.py, 4000 seeds n<=12)
The anchor v = rev[ev-1] is a child of p (or p itself) in every probed run (no ValueError ever), because
ev - 1 is either pre p or post k of a kid k of p.  But the tempting invariant "every stamp below ts satisfies
rev[stamp] = its vertex" fails: 786 pre / 119 post violations among 38660 checked stamps (unvisited old
vertices whose old stamps lie in [c0, ts) were overwritten in rev by newly stamped vertices).  The needed
statement must restrict to vertices whose CURRENT stamp is fresh (visited / restamped) or to the
particular kid k realising lev p.  RV (rev records every logged stamp) is the proved half; the missing half is
"the kid realising the max post, restricted to pre k <= pre trigger, has a fresh post".  Oracle first.

### Anchor-in-list: the right restriction (fk_probe.py, nv_probe.py, nv2_probe.py; 3000-4000 seeds n<=12)
At every locateNext call (7330 calls), for ALL non-vc, non-root w (45102 vertices): rev[pre w] = w AND
rev[post w] = w (NV, 0 violations); the naive version failed only because stale stamps of vc vertices were
included.  Also for kids k of non-vc q with pre k <= pre(trigger): rev[post k] = k (FK, 0/25167).  NV is a
RELOCATION-MOMENT property: at enter/exit moments the post half fails (865 / 3162), the pre half holds.
Consequence: anchor v = rev[ev-1] with ev-1 = max(pre p, max post k over kids k of p, pre k <= tgt) is p
itself or such a kid k (rev[post k] = k via FK), hence v = p or v in kids(p) (anchor in list).  Lean plan:
prove the PRE half as a state invariant (stamps and rev written together: dEnter, plus the vc exemption), and
the POST half for exited and old-region vertices only; derive FK at the relocation.  Not yet proved.

### I2a preservation needs NX (gap_probe.py, 3000 seeds n<=12)
Let m = min old pre over unvisited non-V0 w with a w >= c0.  After every stamping step m - ts >= 0, and m == ts
happens (3554 exit observations, never negative, never at enter once the entered vertex counts as visited).
So I2a ("a w not in [c0,ts)") is exactly "ts <= m", and preserving it across a stamping entry of u needs
NX: any unvisited non-V0 w with a w = ts (the stamp about to be written) is u itself, i.e. the traversal
replays the old order of non-V0 vertices (this is PC).  Lean: I2a is not inductive alone; the joint
statement is I2a together with NX-at-entry, and NX-at-entry is where the child-order/EQ/QE bundles (already
proved: non-V0 kid lists equal the old ones) must be combined with the old interval structure (OldD).

### Correction to the NX note (nx_probe.py, 3000 seeds n<=12)
Entering a non-V0 vertex with old pre >= c0 (1849 cases): old pre > ts ALWAYS (never = ts, never < ts); entering
a V0 vertex 9108; non-V0 below c0 8354.  The earlier "gap == 0 at exit (3554)" observations are the END of the
run (final exit, ts = end of window), not mid-run collisions.  So at every ENTRY moment the strict form holds:
for unvisited non-V0 w with a w >= c0 we have a w > ts.  I2a-strict is preserved by an entry stamp (ts -> ts+1)
trivially, but after an EXIT stamp it needs a w != ts+1 for all unvisited non-V0 w mid-run, which is not local:
it is the counting statement (the window [c0,ts) holds exactly |log| old numbers, all accounted to visited or
V0 vertices), i.e. the pigeonhole route of the original plan.  NX as phrased before is therefore false/vacuous
(no non-V0 vertex ever has a w = ts when entered); drop it.

### COVER (cover_probe.py, 3000 seeds, 41598 moments): the clean counting invariant
At every enter/exit moment, EVERY integer j in [c0, ts) is an old event value (pre or post) of some V0 or
visited vertex (41598/41598, exact).  With Dense (each old number has exactly one owner) this is equivalent to
I2aFull: both old stamps of an unvisited non-V0 vertex avoid [c0, ts).  Lean: I2aFull defined in
DfsDeletionNV.lean (implies I2a).  Proof route: ts - c0 = |lg| (B0.len) and the log is injective into old
events of V0 or visited vertices (each log entry (u,b) consumes a distinct old event of u); counting then forces
equality, so no number of the window is left for an unvisited non-V0 owner.  Needs: (1) each logged stamp of u
equals an old event of ... NOT true in general (stamps are fresh numbers, not u's old events), so the
injection is by the position, not by the value: the correct counting is |window| = |lg| and
|{old events of V0 or visited in window}| >= |lg| via an injective map lg -> events, to be defined by the
pairing (k-th log entry) -> (some old event of V0/visited inside the window).  Oracle the pairing first.

### ExitC: the exit completeness statement (cs_probe.py, csx_probe.py; 3000 seeds n<=12)
At the exit stamp of a non-V0 u (8926 exits): every non-V0 old descendant w of u with a w >= c0 is visited
(4363 checks, 0 violations), and the stronger form holds: every non-V0 w with c0 <= a w <= b u is visited
(5410 checks, 0 violations).  Without the c0 restriction descendants with a w < c0 are unvisited (3456),
as expected.  Defined as ExitC in DfsDeletionNV.lean.  This is the call-spec postcondition CS; by Dense it
also yields the COVER counting at exits (window [c0, ts) is exactly the old events <= b u of V0/visited
vertices).  Proof shape: ExitC(u) from the loop invariant "all kids of u (old non-V0 order, EQ) with
c0 <= a k are visited when the cursor passes them" plus ExitC of each kid (induction) plus the interval
structure OldD (a w <= b u means w is u's descendant or earlier).

### EP derivation (ep_probe.py: 0/2435 violations) -- the joint induction on paper
Statement EP(u): entering a stamped non-V0 u (a u >= c0): every non-V0 z != u with c0 <= a z < a u is visited.
Derivation from the other pieces, for u a child of a tree frame f (tree frames are non-V0: a V0 vertex is a
graph frame as soon as it is entered; graph frames only enter V0 kids):
  (i)  a z <= a f: PC(f) (f visited) or z = f.
  (ii) a f < a z < a u (< b f): z lies in Desc k for a kid k of f, k non-V0 (Desc of a V0 vertex is V0),
       a k <= a z < a u so k precedes u in the OLD kid order = live non-V0 order (EQ, proved).  The loop passed
       k: either k was entered, whence ExitC(k) gives z visited (a z <= b k), or k failed the child test, i.e.
       not overlap and not in vc; with c0 <= a k that means b k < ci0 and k unvisited is excluded by I2aFull(post),
       so k was visited and exited earlier, ExitC(k) at that exit.
Dependencies: PC (induction), ExitC (induction), I2aFull (counting from ExitC + Dense), EQ (done), OldD (done),
loop invariant "kids before the cursor are visited-or-stale".  So the joint statement to carry through dvisit
is (PC, ExitC, I2aFull, UO, RF, RV, EQ, QE ...) with the call spec dvisit(u) :: EP(u) -> ExitC(u).

### I2aFull step analysis (paper, from ExitC + EP; no new probe)
ENTER of non-V0 stamped u: EP(u) puts every unvisited non-V0 w (a w >= c0) after u in the old order, so
a w > a u > ts (probe: a u > ts always), hence a w, b w >= ts + 1 = new ts: I2aFull preserved.  Needs: a u > ts
(not yet derived; it is the BUD-type inequality "stamps never overtake the old numbers of the vertex they are
given to").
EXIT of non-V0 u: ExitC(u) puts every unvisited non-V0 w with a w >= c0 after b u, so a w, b w > b u; I2aFull
for the new ts = ts + 1 needs ts <= b u at the exit (second BUD-type inequality).
ENTER of a V0 vertex (graph frame): needs "no unvisited non-V0 w has a w = ts" -- NOT covered by EP (u is V0);
this is the one step that needs the relocation/parent chain (the trigger is entered under its parent p whose
unvisited later kids start after b p's stamped part).  Open.
So the core numeric inequalities are: (B1) a u > ts at non-V0 entry, (B2) ts <= b u at non-V0 exit,
(B3) V0 entry: unvisited non-V0 w with a w >= c0 have a w > ts.  All three hold in the oracle.
