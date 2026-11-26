# Dominance self-classification for dynamic dominators -- review artifact

Implementation, certification batteries, and benchmark drivers
for *Dominance Self-Classification for Dynamic Dominators:
Fixed-Point-Free Deletion Repair over SGL State*
The manuscript is distributed separately and is not included. File inventory
at the bottom.

## Complexity contracts

The exact deletion-global driver plus ordinary SGL insertion is a proved
fully dynamic maintained-state algorithm: O(mn) worst-case time per update
and O(m+n) space.  Ordinary reachable-to-reachable insertions use SGL
unchanged; the exceptional insertion that reattaches a detached region uses
one static rebuild.  This maintained-state bound is not an asymptotic
improvement over static recomputation.

For one fixed source-bottleneck graph, the shortest two-multipath
certificate has O(MN) total deletion time and O(M+N) space.  The manuscript
does **not** claim that this yields O(mn)-total decremental dominators.
Dominator relinks migrate heads between family quotients and reanchor
surviving input arcs, so the derived graphs do not form one deletion-only
sequence.  A linear-space representation and global charge for those
migrations remain open.  The proved published comparison point for general
decremental dominators is O(mn log n) total time with superlinear space.

## Environment, license, and source repository

Pure standard-library CPython (no third-party dependencies); the paper's
numbers were produced on CPython 3.14 / Windows 11 (single-threaded,
perf_counter timings).  License: MIT (see `LICENSE`, covering every file in
this artifact).  Source repository: https://github.com/GregoryMorse/dyngraph
Provenance: the commit line under "Version" certifies the packaged tracked
files only when the working tree was clean at build time; a WARNING suffix
there means the build preceded the certifying commit.

## Reproduce every number in the paper

All commands run from the artifact root.  Oracle scope, stated exactly:
for the selfdom*/SGL-family drivers every certification workload checks
the maintained dominator tree AND join edges against a full offline
Lengauer-Tarjan oracle after EVERY operation; the literature baselines
(dbs/dsnca/esadecr) maintain no join-edge index, so their per-operation
oracle is dominator-tree equality against a fresh Lengauer-Tarjan run
(an advantage conceded TO the baselines).  Counts are exact (fixed
seeds); timings vary with hardware.  The paper's benchmark tables are
generated from the shipped three-seed sweep (medians with min-max
dispersion); the paper treats ratio differences within ~10% as parity.

    python dom/lnf_probe_lazy_parking.py

The cumulative exact-oracle research probe behind the manuscript's
numbered probe sections.  Section 42 is the Round-155 audit: it corrects
the source-zero certificate test, checks the causal-feed fan intervals,
asserts the fixed-source source-bank completeness locks on the corpus and
60 seeded random deletion words, and exercises the two-level indexed
owner/base scheduler with immediate delete-on-empty.  Section 43 is the
Round-156 audit: it checks the two-forest component-seed reporter on the
corpus, random60, and every four-vertex single deletion; measures shared-
source bank churn through fan12; and tests opaque proper-subset fragment
cuts, including the shared-ladder refutation of one subtree per numerical
batch.  This command is
intentionally much slower than the focused driver batteries because it
replays all historical adversarial sections.

    python dom/lnf_probe_lazy_parking.py --round156
    python dom/lnf_probe_lazy_parking.py --round157
    python dom/lnf_probe_lazy_parking.py --round158
    python dom/lnf_probe_lazy_parking.py --round159
    python dom/lnf_probe_lazy_parking.py --round160
    python dom/lnf_probe_lazy_parking.py --round161
    python dom/lnf_probe_lazy_parking.py --round162
    python dom/lnf_probe_lazy_parking.py --round163
    python dom/lnf_probe_lazy_parking.py --round164
    python dom/lnf_probe_lazy_parking.py --round165
    python dom/lnf_probe_lazy_parking.py --round166
    python dom/lnf_probe_lazy_parking.py --round167
    python dom/lnf_probe_lazy_parking.py --round168
    python dom/lnf_probe_lazy_parking.py --round169
    python dom/lnf_probe_lazy_parking.py --round170
    python dom/lnf_probe_lazy_parking.py --round171
    python dom/lnf_probe_lazy_parking.py --round172
    python dom/lnf_probe_lazy_parking.py --round173
    python dom/lnf_probe_lazy_parking.py --round174

Focused Section-43--50 regressions: compound reporter,
exhaustive4/random60, source-shared churn gauntlet, chain/two-rail space
traps, opaque fragment-cut scheduler locks, the many-spiller cap
counterfamily, multi-era terminal-volume reuse, and the shared/staggered
stretch attacks that refute raw reuse bounds and the general M_rise mass
clause.  Round 159 adds the executable lazy affine path potential,
source-shared nested-ramp tags, immutable fiber interning, and on-demand
head-fiber rank intersection.  Its locks include pointwise exactness on
staggered stretch and split shared ladder, plus zero fiber work on the
witness-churn membership storm.  Round 160 adds version-stamped
geometry-level incremental repair, the length-2048 empty-probe regression,
random signed/cancelling differential tests, breakpoint-certificate causes,
and duplicate/partition/nested geometry-diversity attacks.
Round 161 adds the dynamic source-local colored interval reporter, the
propagated endpoint/zero-cell boundary arrangement, the strengthened
length-2048 empty-fiber lock, the sharp per-wave degree injection, and the
near-full-fiber product refuting its run-total globalization for eager
geometry repair.  Round 162 falsifies the proposed literal Patricia-trie
completion, tests the stronger suffix-shared acyclic word dictionary,
locks coded/block crossings with unbounded tag-to-edge stabbing, and
realizes both near-full and block-crossing fiber incidence in unrestricted
two-rail dominator snapshots.  Its surviving target is explicitly
temporal: one source-path header plus output-sensitive on-demand
header--fiber intersection at genuine causal head events.
Round 163 temporally realizes the block-crossing fibers on the genuine
distinct-slot shadow-fan deletion word.  It refutes absolute owner-value
position headers by a super-mn join even beyond equal-value batching,
verifies the exact optimum-translation
cancellation after passing to slack, and locks the surviving requirement:
one interned normalized causal-expression orbit may cover disconnected
positions before it is joined to a head fiber.
Rounds 164--166 implement the persistent normalized-orbit join, collapse
the old scheduler/divergence accounts to one semantic fragment mass, and
test the genuine staggered-by-blockcross temporal word.  Round 167 proves
that one optimum attainer is semantically sufficient and records why an
eager per-head shear hull repeats the cross-head audience product.  Round
168 corrects the event word to include selected-support hits at unchanged
optimum and proves the support-stamped cursor's causal completeness.  Its
focused locks also show that one raw struck token can name both a new winner
and nonwinners, leaving the shared mixed-seed selection/multiplicity bound
explicit rather than promoting a false logarithmic theorem.  Round 169
implements the linear-size lazy certificate tournament: one attainer
reference per subset node, no delivered source-path tag, threshold-pruned
repair, and exact pointwise winner checks.  Its remaining cost is exposed as
the counted failed-leaf/node-visit mass.  Round 170 installs one shared
certificate per leaf, isolates the eligibility-filtered hard failure mass,
and uses the returning-trigger family to refute constant trigger-pair
charging while saturating only mn.  Round 171 canonicalizes tied realizing
pairs, proves the hard-failure-to-live-deletion-audience injection, and
temporalizes the returning family across source eras.  Its exact remaining
logarithmic obligation is the aggregate live-audience bound; no
unconditional theorem is claimed before that inequality is proved.  Round
172 corrects strict membership to the exact Cartesian `q_T(e)`-before-head
criterion and refutes both endpoint-distance charging and raw completed-level
no-return with permanent counterfamilies.  The surviving audience term is
the shared, eligibility-filtered reset debt at normalized-header granularity.
Round 173 prunes dead/boundary leaves from the strict numerical mass, refutes
completed-optimum monotonicity, bounded migration drop, and positive-slack
no-return, and isolates the hard completed-level barrier as a then-surviving
candidate.  Round 174 refutes both of its requested proof clauses: one exact
word has a cheap positive-slack post-hard reinstall, and a second has hard
trials `7,5` after a private dormant-support strike.  The optional two-bank
causal-quarantine constructor removes that replay exactly by searching live
active co-winners before deferred stale incarnations.  The global
deadline/fallback/re-quarantine mass remains open, so no unconditional
linear-space logarithmic theorem is claimed.  Round 175 makes those banks
literal by detaching a quarantined leaf through its stable shared handle and
routes nonquiet proper strikes as well.  It then refutes the suggested
incarnation count twice: a record has trials `6,7` below one barrier after
reattachment, and the scalable rail continuation gives `t-2` protected hard
fallbacks in one fixed-source incarnation even with high-water re-parking.
The exact residual is the aggregate protected-fallback staircase mass
`P_q=O(mn)`, or a shared source-bank minimum that avoids those validations;
neither linear-space time theorem is claimed before that obligation closes.

    python dom/normalize_dom_text.py

Restores the repository's historical line-ending convention (CRLF for
the TeX paper and artifact manifest; LF for the research log and probe)
and repairs the raw-CR signature of an accidentally decoded LaTeX rho.

    python dom/lnf_bench_dommethods.py --verify-selfdomg

20 seeds x (reducible + unconstrained-random + CFG-like mostly-reducible)
x (mixed n=15/30 + teardown): 94,192 ops, per-op oracle, zero divergences;
prints the SCC statistics quoted in the paper (12,621 non-trivial components,
max sweeps 6, max settlement rounds 5, 6,888 verify-and-adopt checks with
zero adoptions).  Each verify-and-adopt check compares BOTH maintained
structures against the fresh Lengauer-Tarjan computation: the parent map
and the join-edge index (jsucc validated against its definition, not
inferred from parent-map equality).

    python dom/lnf_bench_dommethods.py --verify-selfdomgx

The EXACT-resolution driver (selfdomgx, the paper's headline
algorithm): the IDENTICAL 94,192-op workload matrix, seeds, and
per-operation oracle as --verify-selfdomg, replayed through the exact
driver -- the same 12,621 non-trivial components occur inside 25,902
deletion-global contracted solves, each using one auxiliary graph for
the complete affected level (max 30 vertices at battery sizes).  Every
member is relinked at most once to its final parent, with zero overshoot
and NO verification step.  The
battery asserts the exact machinery fired (non-trivial components > 0)
and that the counted defensive fallback stayed at zero.

    python dom/lnf_bench_dommethods.py --verify-large-dependency-scc

Deterministic irreducible stress test with one complete dependency SCC
of 32, 64, and 128 old siblings.  The three strikes are checked against
a fresh dominator tree; the auxiliary solves use 34, 66, and 130
vertices and never fall back.

    python dom/lnf_bench_dommethods.py --verify-selfdomgw

The dismissal fast-path driver (selfdomgw = selfdomgx behind the
paper's sound O(1) whole-deletion dismissal, its pin lemma): the
IDENTICAL 94,192-op matrix and per-operation oracle again -- 14,236 of
39,343 deletions (36.2%) dismissed in O(1) before any affected-set
enumeration (12,088 pin: the target retains its tree parent as a
predecessor; 2,148 drop: the deleted predecessor was dominated by the
target), zero divergences (the per-op oracle vets every skip).  The
battery asserts both fast-path branches fired and the defensive
fallback did not.

    python dom/lnf_bench_dommethods.py --verify-dismiss

Standalone oracle probe for the dismissal boundary: evaluates the
paper's dismissal predicate (root / drop / pin) against the
pre-deletion oracle tree on 15,292 deletions (general-mixed,
general+reducible teardown, CFG-like) and asserts FULL tree equality
after every dismissed deletion -- 8,584 dismissals (56.1%), zero
violations.  It also measures the boundary negatively: among refused
deletions the two-class witness-pair test (evaluated on the old tree)
would have passed 3,953 times and LIED 82 times (the tree actually
changed) -- the entangled seeds of the paper's boundary remark -- and
it hard-codes the dynamic nonunique-fixed-point example, asserting the
predicate refuses it while the pair test would not.

    python dom/lnf_bench_dommethods.py --verify-phi-lb

The Theta(m^2) lower-bound family (paper thm:philb): feeders + sibling
chain + all feeder edges, replayed at q = 8/16/32 under the shipped
fast-path driver (per-op oracle at the small sizes).  Asserts per size
that the pin/drop dismissal NEVER fires, the tree NEVER changes
(relink counter delta zero), and the instrumented slice/scan counters
equal the closed-form prediction EXACTLY (Phi = 523,650 vs mn = 70,655
at q = 32; Phi/mn doubles with q) -- the shipped enumeration provably
cannot realize the paper's Phi = O(mn) conjecture.

    python dom/lnf_bench_dommethods.py --verify-divcert

Machine-check of the paper's seed-anchoring lemma, strict-gain
potential, and divergent-certificate dismissal against the oracle
after EVERY deletion of reducible+general teardown workloads plus the
Theta(m^2) family: per-vertex certificates built as 2-flows in the
node-split graph (asserted to intersect in exactly Dom(v)); 720
oracle deletions, 7,362 per-vertex dismissals and 328 whole-deletion
dismissals with zero violations, 121 anchor events (every change hit
the deletion target itself), 205 strict-gain checks, 412 critical
deletions that did change dominators (necessity non-vacuous), and
32/48 family deletions whole-deletion dismissed (the misses are the
certificate's own witness feeders).

    python dom/lnf_bench_dommethods.py --verify-dagnca

Machine-check of the paper's DAG-half section (sec:daghalf): on
random-DAG full teardowns (no reachability preservation, cascades run
to the bare root) it asserts after EVERY deletion the predecessor-NCA
identity AND its preorder-extreme (min/max) reduction (35,574
per-vertex identities), plus monotone gain, confinement, and
descendant closure -- the latter three also on general-digraph
teardowns, where the paper's lem:carry claims them (1,763 changed
vertices, 937 confinement and 826 closure events, zero violations) --
and exact per-deletion oracle equality of a reference implementation
of thm:dagls's topological worklist (3,456 deletions, 588 unreach
detaches, 410 relocations, 1,212 quiescent).  At every one of the
410 relocations it additionally verifies the paper's run-contiguity
lemma (lem:runcontig, the fact behind thm:dagtime's timestamp
refinement): for each consumer of a carried vertex, the carried
predecessors form ONE contiguous run of the consumer's
preorder-sorted predecessor set, before AND after the splice --
1,694 run-contiguity checks, zero violations.  It then replays the
Theta(m^2) family (a DAG) under NCA detection: total scan volume
equals a Theta(q^3) = Theta(mn) closed form EXACTLY at q = 8/16/32
(0.19/0.22/0.24 mn, zero relocations and zero relocation charge --
asserted, so thm:dagtime's refined accounting runs the family
log-free -- one quiescent pop per deletion) -- the family that
forces the shipped enumeration to Theta(m^2) runs inside the
conjectured budget under NCA detection.

    python dom/lnf_bench_dommethods.py --verify-certvar

The MOVEMENT-TRIGGERED CERTIFIED VARIANT (selfdomcv): 54,360
operations under a per-operation dominator/join-edge oracle and a
from-scratch reconstruction of every maintained class table.  The
battery exercises the exact two-path dismissal, per-family low-high
orders, eager break reporting, cascading median repair, exact integer
order tags, the Georgiadis--Tarjan static construction rung, and the
metered governor.  Every family refusal is cross-checked against the
two-path flow test; every completed or truncated wave is checked by
the move-exact ledger.  The output reports both the historical
sufficient proxy A_h/N_h and the corrected account

    R_h = sum_{t in T_h} m_h(t) / (N_h M_h).

No boundedness conclusion is inferred from this finite battery.

    python dom/lnf_bench_dommethods.py --verify-fallback-density

The proof-audit battery for the retired fallback arguments.  It first
reproduces the concrete counterexample to the retired criticality
inequality: at L=128 the staircase has A_h=1, n_h=131, m_h=384,
Ucr=154, Uarc=2, while the full measured wave volume is
4731 > 32(131)+512.  Thus 10 n_h A_h=1310 exceeds
m_h+Ucr=538.  It then combines the staircase with an inert dense pad
and end-oracle-checks L=64/96/128, reproducing current family volumes
4,224/9,408/16,640 and one truncation at unbounded average degree.
These instances refute two proof routes but do not themselves decide
the weighted law.

    python dom/lnf_bench_dommethods.py --verify-fallback-counterexample

The round-48 counterexample that decides the weighted obligation for
the shipped repair.  A five-head half-eager stall restarts the whole
family eagerly; p private mirror turnstiles then reuse one shared
entry bank.  The command runs p=1..4 through the full decremental
driver, performs periodic and final dominator-oracle checks, and
asserts the closed forms for N_h, M_h, A_h, and

    F_h = sum_{t in T_h} m_h(t).

It reproduces the finite prefix R_h=0.424361, 0.823631, 1.213255,
1.597717 using r=8p+32.  The mirror rank trace has Omega(r^2)
metered work; taking r=Cp for a sufficiently large fixed C and s=pr
gives R_h=Theta(p) and fallback work Theta(m^2).  Thus the former
weighted conjecture and O(mn) for this repair are false.

    python dom/lnf_bench_dommethods.py --verify-sparse-confirm

Round-56 candidate battery (the candidate remains default-off).  At a hard
governor boundary it peels the least certificate-deficient core X, retains
two witnesses per head outside X, and tests the resulting sparse graph.  The
command defeats the round-48 counter with one cold build, checks the
benign/malign boundary, and runs 60,166 random operations with a
per-operation dominator oracle.  On the L=96 inert dense pad it certifies
the 9,410-edge family with a 286-edge sparse graph and 955 units of measured
peel/input work.  The sparse-extension lemma is exact; the command explicitly
makes no O(mn) claim.  The formerly proposed global lifetime
incident(X_t) bound is refuted by the reusable-selector command below.
Successful confirmations use a
complement-preserving incident-only reinstall and assert zero post-confirm
wave work; exact sparse refusals go directly to the ordinary fallback.

    python dom/lnf_bench_dommethods.py --verify-causal-token-obstruction

Direct-confirmation obstruction for the proposed causal-token proof.
On the same shared-turnstile family, the command asserts
A=ps+1 successful complement-preserving reinstalls and the exact identity
sum_t |X_t| = Ar-1 for p=1..4.  With r=8p+32 and s=pr this is
Theta(p^4) core activations against Theta(p^3) graph arcs, so causal arcs
cannot have globally constant multiplicity and the stronger
sum_t |X_t|=O(m) lemma is false for this constructor.  The measured sparse
construction work remains Theta(mn); the command does not refute the actual
degree-weighted incident-core statement.

    python dom/lnf_bench_dommethods.py --verify-incident-core-obstruction

Exact counterexample to that last degree-weighted statement.  A reusable
selector rotates N turnstile targets through N entry-bank rounds while every
strike peels the same N-vertex amplifier.  An anchored noncausal bank has
N^2 arcs entering that amplifier, so these are genuine sparse-solver inputs,
not irrelevant outgoing updates.  The command invokes the exact
fixed-complement constructor after every strike and asserts

    n = 4N+4
    m = 2N^2+5N-1
    events = N^2
    sum_t |X_t| = N^2(N+1)
    sum_t |delta(X_t)| = N^2(2N^2+7N+1)/2.

Thus the present constructor spends Theta(N^4) against
mn=Theta(N^3).  Closing O(mn) now requires an algorithm that reuses
unchanged sparse-certificate input; no charging proof can establish the
discarded incident-core inequality.

    python dom/lnf_bench_dommethods.py --verify-persistent-token-candidate

Rounds 60--61 dynamic-certificate boundary.  The candidate keeps exactly one
low and one high selected support token per unanchored family head.  The
command first checks the exact five-head exchange obstruction: after one
selected token dies, the surviving token graph plus every in-arc of the
deletion target is not flat, while expanding one supporter makes it flat.  It
also reuses an unchanged same-side reservoir before invoking that expansion.
It then retokenizes the reusable-selector family with permanent
bank/terminal tokens on the common amplifier.  All N^2 entry strikes affect
only their turnstile target, reducing the old Theta(N^4) repeated incident
input to

    m + N^2 n = O(mn).

Every selected token and emitted order is checked after every strike.  A
second complete-family trace then rejects naive supporter full-list
expansion even with the reservoir fast path:

    raw exposure =
      (k-3)(3k^3-35k^2+180k-316)/12 = Theta(k^4)
    m n = Theta(k^3).

Remembering each supporter block once per deletion target reduces the same
trace to Theta(k^3), and the general time ledger becomes nm.  A literal
target--supporter cache can take Theta(n^2) words, however.  Thus the command
certifies both the reuse mechanism and its remaining linear-space boundary;
it does not claim the general O(mn)-time, O(m+n)-space theorem.

    python dom/lnf_bench_dommethods.py --verify-bounded-use-token-candidate

Round 62 exact counterexample to one-use causal tokens.  On the five-head
exchange unit, the first benign selected deletion forces a live old token to
be retired.  After harmlessly deleting every unused alternative, a second
benign selected deletion leaves a flat graph whose only repair reuses that
retired token.  Exhaustive all-order search verifies both boundaries.  The
same command also stresses complete families through seven heads.

    python dom/lnf_bench_dommethods.py --verify-single-relocation-candidate

Exact counterexample to target-only order repair.  A five-head post-deletion
family is flat, but exhaustive checking rejects every position of the struck
head while the complement order is held fixed.  Thus a correct dynamic sparse
certificate must support multi-head block exchange.

    python dom/lnf_bench_dommethods.py --verify-repair-distance-candidate

Finite nearest-order stress test.  It enumerates every order on random flat
families through seven heads and computes the exact minimum Kendall repair
distance after every benign deletion that invalidates the old order.  The
current maximum is 8 on seven heads.  This is a falsification probe, not an
asymptotic theorem.

    python dom/lnf_bench_dommethods.py --verify-monotone-history-candidate

Round 63 audit of three input-reuse shortcuts.  Exact five- and six-head
witnesses reject monotone lexicographic orders and constant two/three-token
side redundancy.  The complete-family trace then keeps every exposed live
arc, separating O(m) newly learned input from the cost of solving it:

    newly learned arcs = (k-2)(k-3)
    static scan volume =
      (k-2)(3k^3-24k^2+69k-80)/8 = Theta(k^4).

Thus monotone retention has the required linear space, but a fresh solve is
still a factor Theta(k) beyond m n.  The command is a dynamic-certificate
boundary, not an O(mn) theorem.

    python dom/lnf_bench_dommethods.py --verify-oriented-token-candidate

Rounds 64--65 exact online-game audit of oriented support states.  An input
arc used below its head and the same arc used above its head encode opposite
precedence constraints.  This distinction absorbs the Round-62 physical-arc
recycling witness, and exhaustive backward induction finds cap-one strategies
for all 1,150 feasible five-head graphs.  Seven heads refute the conjecture.
The command then checks a fourteen-arc family whose three forced betweenness
signs all lose a relaxed cap-one game, even though all optional tokens may be
reused without limit.  It asserts the adversary's first-deletion table and
that removing any optional arc restores a cap-one win.

    python dom/lnf_bench_dommethods.py --verify-oriented-token-counterexample

Alias emphasizing the Round-65 conclusion.  It runs the same complete
five-head census and edge-minimal seven-head refutation.  Therefore no
general cap-one exchange theorem or winning repair exists.

    python dom/lnf_bench_dommethods.py --verify-es-level-exchange-candidate

Rounds 66--67 Even--Shiloach-level exchange probe.  It assigns each head the
minimum total length of two internally vertex-disjoint root paths, a
deletion-monotone label with O(n) finite values.  Exact backward induction
shows that the edge-minimal seven-head cap-one obstruction is won from all
eight initial signs when oriented states are burned only inside a fixed
label and the two states entering v are reopened only when v's own label
rises.  The stronger full-token game also wins on the Round-65 graph (277
states), as do every feasible deterministic five- and six-head sample.  A
separate five-head boundary then keeps every label unchanged while
target-only sparse repair is impossible and one fresh supporter state is
necessary.  Thus the monotone rank absorbs the known reuse obstruction and
removes the global-reset overcount, but still requires a target-local
cursor/exchange theorem.  The command is a falsification probe, not a
general O(mn) claim.

Round 69 records a second ES-compatible route.  Its original cap-two
formulation had a structural gap: uncapped finite flames form a greedoid, but
intersecting a general greedoid with per-head caps need not preserve
augmentation.  Round 72 removes the artificial intersection.  After the
usual vertex split, a new source with exactly two parallel arcs to the old
root caps every local edge-connectivity at two.  Joó's ordinary flame
greedoid therefore already has rank O(n) and its bases are the desired sparse
certificates.  The two-layer nested exchange closes intra-repair rescans;
the later audit below shows that arbitrary-flame persistence is false and
narrows the live object to a shortest two-multipath preserver.

    python dom/lnf_bench_dommethods.py --verify-capped-flame-exchange

Round 72 first exhausts all 1,536 target/subgraph pairs of the complete
four-vertex flow graph and checks the source-bottleneck vertex-split
equivalence and cap.  Round 73 enumerates the transformed graph's 20
rank-11 flame bases, exhibits a failure of one-edge matroid basis exchange,
and proves that the struck instance needs at least two new arcs.  Round 74
then checks Szeszlér's two-branching decomposition for all 20 bases and 422
largest-tight-cut admissions: each admission fills a deficient second-layer
head and strictly shrinks the cut of every unfinished target.  This closes
the O(n)-change and intra-repair-rescan obligations.  The first branching is
ordinary reachability and can be maintained by a linear-space decremental
Even--Shiloach tree within O(mn) total time.  A later same-label deletion can
still expand a second-layer tight cut, so persistence of the boundary cursor
across repairs remains open.  Round 75 strengthens the test to an online
equal-rank burn-once game.  Only 8 of the complete instance's 20 initial
bases win, but every one of the 512 transformed four-vertex subgraphs has a
winning initial basis.  Maximum-survivor-overlap repair wins all 512; a
lexicographic policy has a rank-8 three-basis counterexample.  A separate
five-element greedoid refutes deriving this policy from the abstract greedoid
axioms.  Round 105 also audits the tempting deletion-head shortcut.  A
single flame plus the complete in-list of the struck head fails even
existentially on 104 of all 65,536 five-vertex input graphs; the first
counterexample has four flame bases and none works for every next deletion.
Every graph in that finite census has a working union of at most two flames,
but this is recorded only as finite evidence: it neither proves a general
two-flame lemma nor replenishes the fault layer after a hit.

    python dom/lnf_bench_dommethods.py --verify-shortest-flame-cursor-candidate

Round 76 refutes the resulting flame-specific no-return conjecture.  On the
complete five-vertex graph, greedy maximum-overlap has 270, 63, 18, and then
zero legal burn-once continuations after deletions
(0,1), (0,2), (3,1), (1,2); every final basis must reuse the parked arc
(4,2) while its head label stays four.  A sparse six-vertex graph further
has only 48 winning initial bases among 140 arbitrary flames under
target-local label resets, and its greedy flame loses.  Restricting the
certificate to a shortest two-multipath preserver removes both exact
obstructions: the complete instance has 81=3^4 head-product preservers and
the deterministic continued policy wins, while the sparse obstruction has a
unique winning shortest preserver.  The command now computes every locally
optimum last pair directly, not merely projections of already known global
preservers, and checks their complete headwise products.  At a fixed head
label, optimum pairs only disappear under deletion.

    python dom/lnf_bench_dommethods.py --verify-shared-residual-reparenting

Round 80 re-audits the Round-77 claim and finds that only one direction of
its residual test is valid.  If a non-tree arc is processed strictly before
its head and its residual value equals the head label, it is selectable as
an optimum last arc.  The converse is false: the exact command contains a
seven-vertex graph in which an optimum last arc is first processed at its
own head.  The same boundary persists after the standard vertex split.
Consequently a failed strict path-minimum test cannot retire a parked arc,
and the proposed shared-residual reporter is not proved.

The same audit refutes the Round-78 acyclic equality closure.  Its second
seven-vertex graph has a deletion after which every pair label is unchanged,
yet the strict key-oriented equality graph misses one vertex whose necessary
zero-reduced-cost support points backward in that order.

Round 81 refutes the proposed full cyclic repair as well.  In the permanent
third seven-vertex fixture, deleting (3,6) raises only vertex 6's pair label.
Vertex 3 remains at label five, witnessed by the edge-disjoint pair
0->3 and 0->4->5->6->3, but the full cyclic equality graph reaches only
{0,1,2,4,5} and misses 3.  Its relevant last arc (6,3) has no equality tail
on the reparented tree path 6,1,3.  The command hard-codes this witness; a
1,000-graph seeded extension independently rediscovered it.

Round 82 goes further: an eight-vertex fixture has no post-deletion SPT
whose old-label equality closure reaches every unchanged head.  Round 83
then identifies the correct global object.  Prescribed-last-pair minima
form a rank-two valuated strict gammoid, so the optimum pairs are bases of
an initial matroid.  An uncrossing proof shows that every optimum pair
contains an ordinary-shortest last arc.  Choosing one such member per head
forms an SPT, and the other members are strict Suurballe--Tarjan
companions.  Hence arbitrary local optimum pairs compose into one sparse
shortest two-multipath preserver.

Round 85 strengthens the invariant.  Every ordinary-shortest incoming arc
is a nonloop of the optimum-pair matroid.  Since every basis meets that
tight set, all nontight nonloops form one parallel class.  Tight--tight
failures therefore certify class unions, and nontight loop ambiguity is
resolved by two certified distinct tight classes.  Together with monotone
distance and pair-label levels, this proves O(mn) total oriented-token
multiplicity.  Round 86 charges the rising-label input volume as

    sum_t sum_b indeg_t(b) (ell_{t+1}(b)-ell_t(b)) = O(mn).

The Round-84 closure was nevertheless incorrect.  A token activated
after its endpoints were separated earlier in the same labelling wave must
recover the first extracted vertex on its tree path.  The former
known-union argument works only after the complete extraction order is
fixed; here that order depends on the adaptive relaxations.

Round 86 removes future notification.  Process a head at the deadline
(gamma(b),d(b),b).  A supporting positive-reduced-cost token has smaller
gamma.  A zero-reduced-cost companion is an ordinary-tight unit arc, and
its strict tree-path separator has smaller ordinary distance than b.
Thus every support is already settled at the deadline.  Decremental
connectivity on the ES tree plus dynamic LCA on the top-down Cartesian
separator tree returns an earlier separator in O(1) time.  Starting at the
old label expressed under the new ordinary distances and raising failed
deadlines reaches the exact new label; every raise is one unit of monotone
pair-label increase.  For one fixed source-bottleneck graph, the lifetime
bound is O(mn) time and O(m+n) space.

Round 113 corrects the Round-111 pivot interface.  For a usable non-tree
last arc e=(a,b) whose processing pivot q_T(e) is extracted strictly before
b, the exact minimum pair value constrained to contain e is

    2d(b) + gamma(q_T(e)) + reduced_cost(e).

The strict crossing is essential.  A permanent seven-vertex fixture has a
usable arc 4->6 processed only at its own head.  Its pivot expression is 5
while independent constrained-path enumeration gives 6.  With
LNF_CANONICAL_STRESS7=200, the verifier checks 13,284 non-tree states, finds
that one finite head-boundary mismatch, and finds no finite mismatch among
strict causal states.  Current dominator-family quotient records are usable
by sibling incomparability, but usability alone no longer closes forward
value evaluation.  A named strict causal fiber is a constant-time
Cartesian-pivot query; a head-boundary state has only a lower bound.  The
inverse exposure of dormant fibers remains open as well.

    python dom/lnf_bench_dommethods.py --verify-migration-label-staircase

Round 89 shows why this fixed-graph charge cannot simply be restarted after
a dominator-family migration.  A sparse acyclic graph with n=2k+3 and
m=4k+3 moves one target through sources h_0,...,h_k.  Its positive local
pair-label variation is k(k+3)/2, and restarting the deadline in-list term
pays

    k(2k^2+9k+13)/6 = Theta(k^3),

while mn=Theta(k^2).  Lengauer--Tarjan and an exact path-pair oracle check
every migration and both closed forms at k=4,8,16,32.  Thus a successful
general composition must retain source/arc states and jump directly to new
admissions; local ES rebaselining is asymptotically insufficient.

    python dom/lnf_bench_dommethods.py --verify-global-residual-migration

Round 90 supplies the global normalization that the staircase leaves open.
If e=(u,c) is represented in the current h-family by the child-region arc
a->c, assign it weight d(u)-d(a)+1.  Its quotient reduced cost is then

    1+d(u)-d(c),

independent of h and a, and weighted quotient path-pair optima equal the
original path-pair optima.  Each input arc changes its source/anchor/distance
record only O(n) times, so all quotient-record migration has an O(mn) global
charge in O(m+n) space.

That result does not yet close the general decremental theorem.  The verifier
finds surviving last arcs that become optimum, or whose forced deadlines rise,
while their complete source/anchor/reduced-cost record is unchanged.  It also
checks a long-detour family in which adding 2d(h) to the forced deadline still
allows an unbounded drop at one source migration.  The exact remaining
operation is therefore a linear-space causal blocker-group index: after a
deletion it must report or repartition struck dormant groups in
O(n+reported groups) time without scanning unchanged group members.

Round 91 rules out replacing that reporter by a scalar-variation charge.
Use a main chain h_0,...,h_k, one shared detour chain of length L, and P
parallel last-arc branches at h_k.  Alternating the successive source entries
between the start and end of the detour makes every persistent last arc's
globalized forced deadline rise by L+1 on every second migration.  The
aggregate positive variation is

    P floor((k-1)/2) (L+1) = Theta(P k L).

The graph has n=P+k+L+3 vertices and Theta(n) arcs, so balanced parameters
give Theta(n^3) scalar variation against mn=Theta(n^2).  All oscillations
still coincide with only Pk=O(mn) record moves.  Thus the remaining primitive
must jump directly to the next forced state per changed record or struck
blocker group; unit deadline promotion and high-watermark charging are false.

    python dom/lnf_bench_dommethods.py       --verify-optimum-status-migration-amplification

Round 112 rules out a per-original-arc status-multiplicity replacement.
Two competing detour ladders reset at each successive dominator source.
One fixed last arc consequently leaves and re-enters the optimum exactly
2KL times.  With K=L=Q=t targets, the graph has Theta(t) vertices and
Theta(t^2) arcs, while the targetwise causal-group count is
2t^3=Theta(mn).  The default command checks the closed forms through t=24;
for t<=4 it independently recomputes every relevant constrained pair by
two-unit node-split min-cost flow after every deletion.  Thus O(n) status
changes per input arc is false, but the group-level E x V target remains
tight on the explicit family.  This is a boundary, not the missing inverse
group reporter.

The expanded shared-residual audit also tests the one-pivot-per-head
coalescing shortcut.  One deletion can change forced states at one head whose
before/after pivot names occupy four vertices.  Only one distinct newly
winning pivot is observed per head in the fixed-seed stress, but this is
finite evidence: it does not locate that winner without scanning the
nonwinning states and is not promoted to a theorem.

Round 92 gives the blocker reporter a constant-size exact front end.  Three
local optimum bases expose exactly the coloops of every rank-two last-pair
matroid; composing equal-index choices headwise gives three O(n)-arc shortest
preservers.  A deleted rank-two token belongs to all three banks if and only
if some optimum-pair label changes anywhere, and then the token's own head is
a genuine changed seed.  The shared-residual command checks 500 local coloop covers,
351 composed banks, and 1,500 exact global rise/no-rise bits.

Those three bits do not report the whole changed-head set.  On the permanent
six-vertex fixture the command enumerates every headwise optimum-basis
product, obtains 24 distinct coverage patterns over 68 unchanged
deletion/target pairs, and proves by exact set cover that four global
preservers are necessary.  Thus the remaining operation is specifically the
persistent inter-head next-state propagation after a genuine causal seed;
three static banks cannot replace the blocker-group index.

    python dom/lnf_bench_dommethods.py --verify-blocker-group-amplification

Round 93 fixes the required granularity.  The exact family has

    n=4t+2, m=2t^2+6t+1,

and t^4 forced-value changes of surviving member tokens, including
Theta(t^4) changes while their source/anchor/reduced-cost/distance records
are unchanged.  The same events form only t^3=Theta(mn) targetwise causal
groups.  Thus a member-enumerating reporter is asymptotically impossible;
the transition must retain an opaque group.

The global-residual command now also tracks equality of forced deadlines
through its 6,045 whole-sequence states.  It finds 40 splits, 467 merges,
and three returns after a split.  Its first seven-vertex witness keeps two
incoming records unchanged while their forced-value relation traces

    (5,5), (5,5), (5,6), (6,6).

Consequently scalar-equality buckets are not a refinement hierarchy.  The
remaining theorem must key a group by its causal Cartesian path-minimum
witness and repartition a struck group in O(1) amortized time per output
group without visiting unchanged members.  This operation remains open;
Round 93 does not claim the general O(mn) dominator theorem.

    python dom/lnf_bench_dommethods.py --verify-causal-cartesian-repartition

Round 94 proves the exact geometry of that witness name.  For fixed target
b, the tails with witness q are subtree_C(q) minus the Cartesian child
subtree toward b, and this cell is connected in the free tree.  Under one
consecutive-priority Cartesian rotation q<-r, an old q-member (a,b) moves
to r exactly when r lies on the free-tree path T[a,b].  With points already
filed by current q, this is a one-dimensional colored Euler-interval query,
so its static reporting half takes O(1+k) time and linear space.

The verifier checks 17,664 exact cell/connectedness identities, 1,194
elementary rotations, and 4,658 arbitrary sparse q-groups.  It also records
1,966 cases showing that the promoted Cartesian child subtree is not the
required free-tree cut.  A four-vertex path gives a coordinatewise-monotone
q-equality split and return, with an empty Cartesian cell between the two
nonempty output groups.  The Round-108 caterpillar adds a fixed-coordinate
boundary: its connected b-cell occupies 24 intervals in a fixed free-tree
DFS order on 49 vertices.  Cell connectedness therefore does not provide
the constant-interval inverse index.

    python dom/lnf_bench_dommethods.py --verify-causal-fragment-migration

Round 95 closes the literal member-storage move.  In one group's immutable
Euler occurrence order, an interval strike makes at most three occurrence
intervals.  RAM interval split-find maintains their owners in O(1)
amortized time; at most two previous-occurrence fields change.  A whole
q-to-r descriptor move, including a later q return, touches no member.  The
default audit checks 167 cuts and moves plus a 96-color filter fixture.

This does not yet close the semantic reporter.  Keeping equal-name returning
fragments separate can repeatedly report many fragments for one opaque
group.  Coalescing them and later splitting again is union-split rather than
split-only, and a global spatial reporter can expose arbitrarily many
wrong-witness colors.  The unrestricted split/coalesce/owner interface
contains dynamic predecessor and is subject to the RAM lower bounds for
union-split-find.  A monotone five-vertex path fixture also rules out stack
rollback: its prefix-minimum boundaries trace
(), (4), (2,4), (1,2,4), (1,2), (1,4).
The remaining primitive must therefore exploit a stronger flame-specific
restriction or the O(n) batch budget: an opacity-preserving,
category-selective reporter whose time is proportional to semantic output
groups, not accumulated fragments.  No such dynamic structure, and hence
no general O(mn) decremental dominator theorem, is claimed here.

    python dom/lnf_bench_dommethods.py --verify-causal-record-fibers

Round 96 supplies the flame-specific restriction and removes this
union-split obligation.  The semantic object is the complete targetwise
quotient-record fiber

    (c, idom(c), anchor, 1+d(u)-d(c), d(u), d(c)).

All members of one fiber project to the same weighted quotient arc
anchor->c.  They therefore have the same exact constrained pair value and
the same Cartesian witness in every snapshot.  A witness change or return
moves one fiber header and cannot split its members; a member split occurs
only on a quotient-record change already charged by the O(mn) migration
account.  The old equal-deadline split-return example uses two different
fibers, while the t=12 shared-detour amplifier collapses 144 member arcs to
12 targetwise fibers.

The additive O(n) batch budget now rebuilds the O(n)-total family
Cartesian/NCA snapshots and freshly names every already exposed fiber state
in O(n+new states) time.  Because old witness buckets are discarded, a
return coalesces by one header write and wrong-witness spatial matches are
absent.  The default audit checks 20,752 duplicate-member identities, 3,077
post-record-migration fibers, 220 exact weighted-quotient duplicate pairs,
and 9,094 freshly bucketed states.

This closes atomic member ownership, but not yet the larger semantic group
that can span several endpoint pairs.  The remaining operation precedes the
batch reset: starting from the genuine three-bank seed, expose the next
causal minimum without scanning all other endpoint bundles.  The tight-pivot
equation validates a current trial; it does not predict an arbitrary future
forced deadline.  Round 96 therefore narrows the open theorem to causal
exposure/propagation and does not claim the general O(mn) decremental result.

Round 97 removes the inter-head half of that propagation.  Let H be the
union of the three current coloop-cover banks.  H has O(n) arcs and preserves
every old optimum-pair label.  After deleting e, the subgraph sandwich

    label_(H-e)(v) >= label_(D-e)(v) >= label_D(v)

implies that every genuinely rising head is contained in the set whose
label rises in H-e.  One bounded-integer static wave on H-e computes this
candidate set in O(n) time.  False candidates are harmless because the
additive batch allowance already pays for one validation at every head.

The shared-residual verifier now asserts this envelope.  Its default 1,500
bank-deletion probes cover all 1,033 genuinely rising heads.  No false head
is observed in that finite battery, but support equality is not claimed:
the sparse post-deletion numeric label vector is inexact in 389 probes.

This still does not close the complete theorem.  At each candidate head the
algorithm must refresh its frontier and expose the next causal minimum
without scanning all other incoming endpoint bundles.  The sparse union
provides an upper label, not the exact new full-graph label, and the
tight-pivot equation validates only one current trial.  Thus the remaining
operation is now target-local future-deadline discovery rather than global
head propagation.

Round 98 tests the strongest direct separator shortcuts and refutes the two
persistent ones.  In the default exact battery only 4 of 489 newly winning
last-arc states have a final Cartesian separator in the changed-head set.
For raised forced deadlines a separator obtained from the post-deletion ES
tree and the rebased lower labels has zero observed misses (437/437 in the
higher-indegree audit), but the corresponding pre-deletion separator misses
402 cases and the final separator misses 429.  The zero-miss witness is
therefore not a maintained inverse index: it exists only after tree
reparenting, and discovering which dormant endpoint paths acquire it is the
same unresolved dynamic-tree path-minimum reporting operation.  The audit is
evidence, not a promoted theorem.

Round 99 separates the static and dynamic versions of that operation.  Once
the post-deletion tree is fixed, scanning every fiber and applying one NCA
query rebuilds the inverse witness buckets in O(m+n) time.  The missing
theorem must avoid that scan after ES reparenting and use only
O(n+reported states) time.  The new

    python dom/lnf_bench_dommethods.py --verify-three-bank-union-support

command also rules out bypassing the reporter by declaring the sparse bank
envelope exact.  Its explicit cap-two source-bottleneck fixture has a valid
local coloop cover for which deleting h->y leaves the full target pair value
7 but raises the bank-union value to 8.  The same command performs 81,200
higher-indegree deletion/target checks with 5,208 genuinely omitted input
arcs; no further false support candidate is observed, which is finite
evidence only.  Round 99 does not promote the inverse reporter or the general
linear-space O(mn) decremental composition.

Round 100 proves a useful coarsening and rules out a tempting nonspatial
shortcut.  Fibers projecting to one nonsource quotient endpoint pair a->c
satisfy

    theta_h(B) = beta_h(a,c) + weight(B)

and share one Cartesian witness.  Direct source copies have one exclusion
exception, handled by the two minimum offsets.  Thus one endpoint pair is a
constant-cap affine causal bundle: different weights are offsets under one
common blocker value.

Keeping those fibers separately in a lazy heap at their last exact
deadlines still loses a logarithm.  The commands

    python dom/lnf_bench_dommethods.py --verify-record-fiber-deadline-charge
    python dom/lnf_bench_dommethods.py --verify-lazy-fiber-heap-amplification

first exhibit simultaneous rises of distinct unchanged-record fibers, then
audit a balanced family with n=4t+2 and m=2t^2+6t+1.  Per target/source the
separate-entry heap performs
sum_(p=1)^t floor((t-1)/p)=Theta(t log t) stale validations, for
Theta(mn log n) overall.  One affine-bundle shift handles the same common
change.

Round 101 shows that one lazy item per endpoint bundle is still too fine.
The new command

    python dom/lnf_bench_dommethods.py --verify-lazy-endpoint-bundle-heap-amplification

uses a long bypass to make x_1,...,x_t different immediate children of every
current family source.  Hence x_p->v_q are genuinely distinct quotient
endpoint bundles, not parallel fibers.  Their records stay fixed through
t-1 shared-detour increases, and the separate bundle heap again performs
sum_(p=1)^t floor((t-1)/p) validations per target/source:
Theta(mn log n) overall on n=7t+5, m=2t^2+11t+4.  The audit checks exact
immediate dominators and migrations through t=12 and the closed forms
through t=96.

Endpoint bundles are therefore atomic storage objects, not the final
reporting granularity.  The remaining post-ES reporter must maintain a
causal minimum spanning distinct endpoint pairs and survive later
split/return behavior.

Round 102 proves that a migrating old-sibling region enters its destination
family as a batch of new heads with no arc into a pre-existing head.  This
removes one structural insertion hazard, but old-family contraction can
still change shortest-tree paths of unchanged endpoint pairs.  The command

    python dom/lnf_bench_dommethods.py --verify-flame-winning-group-return

also gives an exact fixed eight-vertex family in which two unchanged optimum
last arcs have causal-name trace (h,h),(r,h),(h,h), while their common
optimum pair label remains six.  A permanent optimum group can therefore
split and return without a record admission or label rise.  The command
checks the exact paths, labels, records, tight-pivot equations, and 360
random sink-admission deletion instances.  Round 102 confines the remaining
operation to the old-family contraction/reparenting reporter; it does not
promote the general O(mn) composition.

    python dom/lnf_bench_dommethods.py --verify-old-family-contraction-projection

Round 106 separates the selected current product from the future dormant
state. After settling a deletion under the old child partition, every
selected optimum last-pair basis at a retained head projects through the
old-family contraction and remains optimum. The command checks 3,032
reachable graphs, 5,042 dominator-changing deletion transitions, 5,301
retained heads, and 6,042 optimum old-partition bases. This removes a
current-certificate exchange, but it does not update unselected forced
deadlines needed after a later deletion; DEC-log-L and DEC-ES remain open.

    python dom/lnf_bench_dommethods.py --verify-noncoloop-product-locality

Round 107 proves a stronger head-local product sandwich. If a deleted token
e entering b is not a coloop of b's optimum last-pair matroid, every old
optimum basis at every other head survives, while b loses exactly the bases
containing e. Hence only coloop deletions can start a cross-head wave. The
command checks 809 finite rank-two graphs, 6,624 noncoloop deletions, 30,661
head-family comparisons, and 59,017 surviving optimum bases. This removes
noncoloop repairs from the dormant global reporter. It does not close the
coloop-wave propagation after family contraction, so neither linear-space
general decremental total-time theorem is promoted.

    python dom/lnf_bench_dommethods.py --verify-historical-family-refinement

Round 103 checks the exact alternative that freezes gained dominator regions
as immutable atoms. Round 104 strengthens the representation: every atom is
a canonical subtree of the initial dominator tree. Its source membership and
source-dependent tail anchor are constant-time current-ancestor plus
initial-tree NCA/level-ancestor queries, so identity needs no stored history.
The resulting historical family quotient remains faithful and evolves only
by sink admissions, deletions, and nondecreasing regional weights. The
command checks 320 random reachable graphs, 2,559 deletions, 3,471 canonical
atom admissions, 18,126 exact connectivity comparisons, and 31,965 each of
static source-membership and anchor identities. Its shortcut-chain fixture
gives the remaining state boundary: at n=96 there are 4,560 simultaneous
live historical certificate records but only 95 current records. Thus the
unproved alternative is a linear-space shared-state implementation for
these implicit source copies, not a historical naming oracle. The current
causal reporter route remains open as well. A second sparse distinct-anchor
amplifier has Theta(mn) different live input-arc/source/anchor triples; at
n=97, m=144 it gives 2,352 source copies and 2,304 target-anchor pairs.

The capped-flame command then retains the Round-71
complete five-vertex
regression: all 4,081 cap-two flames and all 6,346,561 ordered unequal-size
feasible pairs augment.  The general exchange theorem now comes from Joó's
ordinary flame greedoid on the transformed graph, not from this census and
not from a capped-greedoid inference.  Round 71 also proves an abstract
uniform-greedoid-basis deletion lemma: against an oblivious deletion sequence,
a uniformly resampled rank-r basis is hit O(r log m) times in expectation.
An efficient exact uniform sampler is still missing.  This remains an
independent randomized route; Rounds 80--82 retract the deterministic
Round-78 linear-space O(mn log n) fallback.

    python dom/lnf_bench_dommethods.py --verify-two-fault-certificate-epoch

Round 70 one-hit certificate-epoch probe.  A two-fault single-source
reachability subgraph of the vertex-split graph preserves dominators after one
retained input-arc deletion.  Every later deletion outside that certificate is
then dismissed by a subgraph sandwich; only a second retained-arc hit exhausts
the guarantee.  The command minimizes the certificate on a complete
five-vertex flow graph (12 of 16 arcs) and checks all 192 combinations of one
certificate hit and later outside-certificate deletions.  The associated bank
lemma says p certificates of maximum input-arc membership L require at least
ceil(2p/L) deletions to exhaust.  A near-linear low-overlap replenisher remains
missing.  The depth-refined ES deadline construction above solves the fixed
source-bottleneck problem; the migration staircase prevents promoting it to
general decremental dominators without a new persistent source/arc-state
theorem.

    python dom/lnf_bench_dommethods.py --verify-sink-extension-fault-layer

Round 110 sink-admission fault-layer probe.  If H preserves old-source
reachability for a mixed fault budget and a new vertex batch has no arc back
into the old graph, H plus the batch arcs preserves the same fault budget on
the extension.  The command greedily minimizes certificates on 240 fixed-seed
instances and checks 16,206 mixed edge/vertex-fault signatures, including
transitivity through a second sparsification.  It also pins two boundaries:
ordinary dominator-equivalent certificates do not compose under arbitrary
unions, and one retained-certificate hit can leave a later
input-edge/query-vertex fault uncovered.  Thus sink admission initializes the
current new heads without scanning unchanged old input, but a near-linear
fault-layer replenisher after a certificate hit remains the exact unproved
operation.  The enlarged Round-111 stress also refutes a structural-hit
shortcut: 140 of 2,218 dominator-changing certificate hits still lose the
next mixed edge/vertex-fault layer.

Round 114 audits the static dual-fault shortcut.  A linear-size mixed
input-edge/query-vertex certificate remains a full mixed certificate after
every deletion outside it.  A deletion of one of its retained input edges
still gives the exact current dominators, but consumes the input-edge layer:
a later input-edge/query-vertex test would be a third fault relative to the
old snapshot.  The known static constant-fault construction therefore does
not supply the missing online replenisher.  The same operation remains
necessary even for an O(mn log n)-total, O(m+n)-space claim.

Round 115 audits a rank-two valuated-tree shortcut inside the shared-residual
command.  The permanent six-vertex cumulative-deletion fixture keeps head
1's optimum pair value equal to 3 and keeps all four tested last arcs alive,
but rotates their tropical quartet sums from (9,8,8) to (9,10,9).  Optional
`LNF_CANONICAL_STRESS4=100` and `LNF_QUARTET_WORD_STRESS=20` checked 24,220
finite fixed-label cumulative quartets and found 2,091 refinements, 172
contractions, and seven rotations.  Thus the complete constrained valuation
has no persistent compatible tree topology.  The optimum initial matroid
still has its proved monotone coarsening, but that alone does not implement
the target-local inverse reporter.

    python dom/lnf_bench_dommethods.py --verify-freeze

Machine-check of the witness-certificate lemmas (freeze, branch
coalescence, separation) against the oracle after every deletion of
reducible+general teardown workloads: 6,300 deletions, 627,337 checks,
zero violations.

    python dom/lnf_bench_dommethods.py --verify-treesgl

Recertification of METHOD_TREE_SGL after its over-strict sanity
assertion (dominators.py) was made exact: 61,211 ops per-op oracle on
general+CFG-like workloads at n=15/30, plus the original failing bench
configuration (general-mixed n=320 seed=320000, 4,000 ops) per-op --
65,211 ops total, zero divergences.

    python dom/lnf_bench_dommethods.py --verify-fallback

Forced-path certification of the ATOMIC global fallback: the referee's
3-vertex reversal (which hung the earlier non-atomic fallback) plus a
battery routing EVERY non-trivial component through the fallback --
8,604 ops per-op oracle, 2,223 forced fallbacks, zero divergences.

    python dom/lnf_bench_dommethods.py --verify-unreach

Targeted certification of the unreachability (detach/reattach) wrapper
(referee rounds 4-5, extended with the exact driver): an
unreachability-heavy generator whose removals
may disconnect whole regions replays selfdomg-v (instrumented),
selfdomg-u, selfdomgx, selfdomgw, and sgl -- 20 seeds x n=15/30,
135,885 ops per-op oracle,
zero divergences.  The battery censuses the wrapper events from the
driver's own state and asserts they occurred (it cannot pass
vacuously): 923 detaches, 252 multi-vertex regions (max 17 vertices),
778 boundary targets over 427 nonempty-boundary detaches, 170
multi-target detach events (max 9 targets), 529 region reattachments
(max 17 vertices), 223 back-to-back detach pairs.  Round 5: the
wrapper repairs any nonempty-boundary detach by ONE fresh
Lengauer-Tarjan computation over the (provably exact) attached set,
adopted atomically, in EVERY selfdomg-family mode -- no local
boundary-target
reprocessing, so the single-target and multi-target proof obligations
are gone.  The battery counts 1,708 static recomputations and asserts
the count equals four times the censused nonempty-boundary detaches
(427 per driver): the wrapper fires exactly when the paper's
unreachability-wrapper lemma says it must.

    python dom/lnf_bench_dommethods.py --verify-baselines

Certification of the literature baselines (dom/lnf_dom_baselines.py):
DBS + DSNCA (Georgiadis-Italiano-Laura-Santaroni 2012) on reducible AND
unconstrained workloads, mixed + teardown (67,632 ops per-op oracle),
and the ESA 2019 decremental derived-edge algorithm on reducible
teardowns, its class, including bench-scale per-op spot checks at
n=80/160 (4,140 ops per-op oracle); zero divergences -- 71,772 total.

    python dom/lnf_bench_domrealcfg.py

Real-CFG experiment: replays the frozen sha256-pinned 80-procedure
IDA-export sample (lnf_audit/samples/irred_realcfg_sample.tsv; selection
rule: seeded sampler, seed 0, 20-300 edges over the six-binary corpus)
through every driver, both selfdomg modes included -- insertions in
export order (multi-source arrival), then a seeded
reachability-preserving teardown protecting the initially reachable
blocks; one shared trace per CFG.  The 80 sampled CFG files SHIP in this
artifact under cfgs/ (all are tracked in the public repository; the
Windows-binary ones as sanitized topology-only exports), so this command
works from the artifact root with no environment setup; set CFG_DIR to
use a different corpus checkout.  Per-CFG raw measurements (with a mode
column) are written to dom/data/dom_realcfg_results.csv; a copy of our
run ships in this artifact.  Every replay ends with the end-of-run
oracle, and every driver-op on the n<=40 CFGs is per-op-oracle-checked.

    python dom/lnf_bench_dommethods.py --bench-csv
    python dom/dom_results_tables.py

Machine-readable three-seed sweep of the full workload matrix at
n = 40/160/640 (every run oracle-checked at end; the general families
run all three selfdomg-family drivers -- selfdomg-v, selfdomg-u, and
the exact selfdomgx --
recorded in a mode column) written to dom/data/dom_bench_results.csv
(a copy of our run ships in this artifact), then aggregated by
dom_results_tables.py, which emits medians with min-max dispersion
(dom_paper/dom_bench_tables.tex) AND the tabular bodies of the
paper's Tables 2 and 3 as standalone files
(dom_paper/dom_tab_red640_body.tex, dom_paper/dom_tab_general_body.tex)
that the manuscript \input{}s directly from its own build directory
-- the printed tables cannot diverge from the raw data because no cell
is hand-copied.  These TeX fragments are paper-only and are not shipped;
the shipped CSV and generator reproduce them.

The selfdomg battery also prints measured depth overshoot (30,266
level units / avg 1.17 per deletion / max 35; candidate-weighted
109,533), the fallback counter (0), and the selfdom battery prints
the live re-test counter (0 on reducible, as the paper's invariant
(I2) predicts).

    python dom/lnf_bench_dommethods.py               # verify_mode + reducible bench n=40..320
    python dom/lnf_bench_dommethods.py --bench640    # reducible benchmarks, Table "red640"
    python dom/lnf_bench_dommethods.py --bench-general     # general+CFG-like n=40..320
    python dom/lnf_bench_dommethods.py --bench-general640  # general+CFG-like n=640, Table "general"

## Generated benchmark tables

The three TeX table fragments are paper-only generated outputs and are not
shipped. Regenerate them from the shipped CSV with
`python dom/dom_results_tables.py` (it writes them into dom_paper/).

## Version

git commit 18b6525d2866a7b8042177baedae474370725ed6 (every packaged tracked file is clean at this commit; per-file SHA-256 in MANIFEST.sha256)

## Files

- `LICENSE` -- MIT license covering every file in this artifact
- `graph.py` -- Tree (levels, lca, isAncestor, relink), DisjointSet, digraph utilities
- `dfs.py` -- dynamic DFS backend (only the DFS-based lnf/dfsonly baseline drivers use it)
- `dominators.py` -- SGL insertion, IDF, deletion methods (SGL set/original/tree, localized Lengauer-Tarjan = certified fallback), per-op oracle check_dom
- `sccreach.py` -- Tarjan SCC (import dependency of the offline oracles)
- `cfg.py` -- Digraph convenience wrapper (import dependency)
- `bfs.py` -- BFS layer (import dependency of cfg.py only; not exercised)
- `lnf.py` -- FROZEN legacy monolith (import dependency of cfg.py only; not exercised)
- `lnf/lnf_common.py` -- LNF state constants/init (import dependency of the baselines)
- `lnf/lnf_offline.py` -- offline oracles incl. Tarjan reducibility (workload generators use it)
- `lnf/lnf_red.py` -- reducible LNF maintenance (import dependency of lnf_bench_compare)
- `lnf/lnf_dom.py` -- LNF-fused dominator experiment (import dependency of lnf_bench_compare)
- `lnf/lnf_inc_unionfind.py` -- union-find insertion experiment (import dependency of lnf_bench_compare)
- `lnf/lnf_bench_compare.py` -- reducible workload generators (reachable model + reducibility oracle) and the DFS-based baseline drivers
- `dom/lnf_bench_dommethods.py` -- THE PAPER'S DRIVER: selfdom/selfdoml/selfdomg/selfdomgx/selfdomgw implementations (selfdomgx = the exact contracted-solve algorithm of the paper's exact-resolution theorem; selfdomgw = selfdomgx + the sound O(1) whole-deletion dismissal of the pin lemma), general + CFG-like workload generators, certification batteries, benchmarks
- `dom/lnf_dom_baselines.py` -- literature baselines: DBS + DSNCA (Georgiadis et al. 2012) and the ESA 2019 decremental derived-edge algorithm, certified by --verify-baselines
- `dom/lnf_bench_domrealcfg.py` -- real-CFG experiment: frozen 80-procedure IDA-export sample, shared build+teardown traces, per-op oracle on small CFGs, all drivers
- `dom/dom_results_tables.py` -- table generator: medians + min-max dispersion from the --bench-csv sweep
- `lnf_audit/samples/irred_realcfg_sample.tsv` -- frozen real-CFG sample manifest (sha256 + path per file; selection rule: seeded sampler, seed 0, 20-300 edges, 80 files)
- `dom/data/dom_bench_results.csv` -- shipped raw results of the three-seed benchmark sweep (--bench-csv; selfdomg-v/-u and the exact selfdomgx as explicit drivers, mode column)
- `dom/data/dom_realcfg_results.csv` -- shipped per-CFG raw measurements of the real-CFG experiment (mode column)
- `dom/RESEARCH_LOG_dom.md` -- the round-by-round research log: which adversary was built when, which conjecture it killed, and which rule was replaced -- kept out of the manuscript deliberately, and referenced from it
- `dom/lnf_probe_lazy_parking.py` -- reproducible exact-oracle research probe for the maintained parking, migration, certificate, Round-155 source-bank/indexed-handle audits, Round-156--158 reporter/mass counterfamilies, Round-159 lazy path-reference/fiber gauntlet, and Round-160 incremental geometry/cause attacks, Round-161 propagated-boundary/colored-index proof and incidence-product attack, and Round-162 Patricia/word-DAG crossing refutations, plus Round-163 temporal crossing/normalized-header separation and Round-164--175 normalized-orbit/one-attainer tournament, reset-debt counterexamples, literal quarantine, and constant-incarnation counterexamples
- `cfgs/kernel32.dll_sanitized/func_IsThisAVolumeName.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_StopActivity@WpnTileNotificationActivity@TileBadgeProviderTelemetry@2@MAEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__SdbpInitializeSearchDBContext@4.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_GetGuid@CTrayItemIdentity@@QBEAU_GUID@@XZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_MicrosoftTelemetryAssertTriggeredWorker.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_GetWindowWorker@@YAPEAUtagWND@@PEAU1@IH@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_sub_18003F01E.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_DrawBox@@YAHPEAUHDC__@@PEAUtagRECT@@I@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_LaunchNotificationCenter@CNotificationCenterButton@@AAEJW4InputType@NotificationCenterUITelemetry@@W4InvokeMethod@3@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__ProcessOrderTab@CTaskBand@@IAEJPAUHWND__@@0@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_AslpFileGetPeExportNameExeWrapper.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_AddString@CSimpleEnumString@@QAEJPBG@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_GlobalFlags.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_SkipUnsortable.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_AslStringXmlSanitize.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__UpdateHotkey@CTray@@IAEJPAUHWND__@@PBU_ITEMIDLIST_ABSOLUTE@@1@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_StuckAppChange@CTray@@UAGXPAUHWND__@@PBUtagRECT@@1H@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_93690.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__OnAppBarCallback@CSecondaryTray@@AAEXIJ@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_R_lambda_9ef884c82e53637f0bfb8c98b07276c0_@@QBEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__HandleDesktopVisibilityChanged@CTray@@IAEJHPAX@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_GetThumbBarRectFromIndex@CTaskListThumbnailWnd@@UBGHHPAUtagRECT@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_RecalculateEnabledState@CTrayButton@@QAEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_96240.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_ScaleByDPI@TrayDPIHelpers@@YGXPAUtagSIZE@@IW4ScaleModifier@1@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__SdbpGetNextTagId@8.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_WerpPathTail@@YAPEBGPEBG@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_1TrayUI@@UAE@XZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_CreateObject@CTaskBar@@UAGJABU_GUID@@PAUIUnknown@@0PAPAX@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_SendMessageW.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__RegisterAppInLockScreenSlot@@YGJW4LOCK_SCREEN_APPLICATION_CAPABILITIES@@PBGABV$ComPtr@UILockScreenApplicationManager@@@WRL@Microsoft@@I@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_InvalidateDirtyItems@CTaskBtnGroup@@UAGXPAUtagPOINT@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_SdbGetFirstChild.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_NotifyFailure@$ActivityBase@VTrayNotificationAreaLogging@@$00$0EAAAAAAAAAAA@$04$0CAAAAAA@U_TlgReflectorTag_Param0IsProviderType@@@wil@@UAE_NABUFailureInfo@2@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__HasRunStuffBeenDone@0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_StartActivity@DesktopLivePreviewTriggered@TrayTelemetry@@QAEXW4InvocationType@2@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_MakeIconicThumbnailSource@@YGJPAUIImmersiveApplication@@PAPAUHWND__@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_StopActivity@CoCreateInstanceAsSystem@CoCreateInstanceAsSystemTelemetry@@MAEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_Create@CShowDesktopButton@@SGPAUHWND__@@PAU2@IPAUHINSTANCE__@@PAUITrayComponentHost@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_Evaluate@OOBEScenarioEvents@details@Health@OOBE@@AAEJXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_ParseDpiAwarenessElement@@YAAW4DPI_MANIFEST_VALUE@@XZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_AutoPilotGetOobeSettingsOverride@AutoPilotUtils@@YGEW4AutoPilotOobeSetting@AutoPilot@Service@EnterpriseDeviceManagement@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_1CAA0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_IsUserEligibleForScoobeSession@ScoobeEligibility@@YG_NP6GHXZP6G_N_NP6G_NXZ2222002@Z@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_GetShortPathNameA.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_s_WndProcBase@$CWRLImpWndProc@VCPearl@@@@KGJPAUHWND__@@IIJ@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_CreateDesktopExA.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__EnsureCount@$NativeString@V$LocalMemPolicy@G@Internal@Windows@@@Internal@Windows@@AAEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__AddGhostPinnedItem@CTaskListWnd@@IAEJPAUIDataObject@@PAPAUITaskGroup@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/vsftpd/func_sub_118B0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_ShimExceptionHandler.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_RtlStringVPrintfWorkerW.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_204D0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_BaseDllFindIniFileNameMapping.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_$MakeAndInitialize@VBadgeVisualFactory@@UIBadgeVisualFactory@@AAI@Details@WRL@Microsoft@@YGJPAPAUIBadgeVisualFactory@@AAI@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_RecordCachedSRUMUsageUnderLock@FeatureStateManager@details@wil@@AAEXXZ.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_WilApi_RecordFeatureUsage@details@wil@@YGXIIIPBD@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__lambda_cbdc2e914d3691d78f31e20e912ed36e_operator().gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__OnAppBarMessage@CTray@@IAEJPAUtagCOPYDATASTRUCT@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_s_MonitorEnumProc@CTaskListWndMulti@@KGHPAUHMONITOR__@@PAUHDC__@@PAUtagRECT@@J@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_LoadIcoCur@@YAPEAUHICON__@@PEAUHINSTANCE__@@PEBGPEAGKKI@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_SetSysColorsTemp.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_TileRequestNotificationCompleted@TileBadgeProvider@@UAGJPBU__MIDL___MIDL_itf_wpnplatform_0000_0015_0003@@K@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/vsftpd/func_sub_164F0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_Invoke@CTrayToastInfoTip@@UAGJPAUIToastNotification@Notifications@UI@Windows@@PAUIToastFailedEventArgs@345@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__OnCDNotify@CTrayNotify@@IAEJPAUHWND__@@PAU_NMTBCUSTOMDRAW@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__RunDlgThreadProc@CTray@@IAEKPAUtagRECT@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_ReuseDDElParam.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_RtlCaptureLargeAnsiString@@YAHPEAU_LARGE_IN_STRING@@PEBDH@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_StringCbCopyW.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/vsftpd/func_sub_14FF0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/kernel32.dll_sanitized/func_WerpReportFault.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_s_AppReadinessInboxGroupStartMethod@CLogonTaskFramework@@CGJPAV1@PAVLogonTask@LogonFrameworkTelemetry@@@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_3CBD0.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_StringCchCopyNW@@YGJPAGIPBGI@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/user32.dll_sanitized/func_TabbedTextOutW.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/sendmail/func_sub_52810.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_QueueBackgroundSRUMUsageReporting@FeatureStateManager@details@wil@@QAEXIGI@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func__MD5Final_DUP@4.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
- `cfgs/explorer.exe_sanitized/func_BandSite_FindBand@@YGJPAUIBandSite@@ABU_GUID@@1PAPAXPAHPAK@Z.gdl` -- frozen real-CFG sample member (IDA GDL export; sanitized = topology-only)
