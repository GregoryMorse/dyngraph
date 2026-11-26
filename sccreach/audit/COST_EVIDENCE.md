# Cost evidence (R05)

Python evidence, not Lean. Data: `evidence/R05/*.csv`, `evidence/R05/summary.json`; code: `ref/cost.py`,
`ref/run_cost.py`. Every instrumented run is checked against the uninstrumented model (same final state,
ground-truth exact). Exponents are least-squares slopes on log-log data over sizes up to n = 122 and are
finite-size estimates, not proofs.

| Family | Claim tested | Result | Verdict |
|---|---|---|---|
| F1 layered 2-cycles, 4k+2 vertices | E04: printed "visited once" | printed Alg. 1 with LIFO: exactly 2^(k+1)-1 visits (k = 12: 8191); root-based test: 2k+1 visits, each root once; FIFO: no blow-up | E04 confirmed as a worst case over valid choices |
| F2 layered deletion (k ancestors, k successors, k sinks; m = Theta(n^2)) | E05(a): deletion O(m+n^2) | union cost exponent 3.07 in n (total 2.78); total/(m+n^2) grows from 0.8 to 4.0 over the range | E05(a) confirmed: cost grows like n*m, not m+n^2 |
| F3 hub split (transitive tournament behind a hub edge) | E05(b): Nuutila with reach costs Theta(\|S\| m_S) | closure exponent 2.93; total/(m+n^2) grows to 10.5 | E05(b) confirmed under the set-union closure model |
| F4 halves | COR-19: n^2/4 unions on insertion and subtractions on deletion | union cost = (n/2)^2 + O(n) on insertion; deletion total exponent 1.82 | COR-19 holds as a lower bound for explicit sets |
| F5 union-find depth | E07: chain of depth n-1 built by merges | printed Alg. 1: max depth 2 for 512 merges and over 200 random insert/delete sequences; released code: depth 511 for 512 merges | E07 restated: see below |
| F6 storage | E16: transitive tournament is the storage maximizer | tournament: n(n-1)/2; with self-loops: n(n+1)/2; exhaustive maximum over all digraphs with n <= 4 equals n(n+1)/2 | E16 confirmed |

## E07 restated

The planned erratum ("a single find can cost Theta(n) after repeated merges") does not hold for Algorithm 1 as
printed: line 8 applies `find` to every vertex of `reach[yc] U {yc}`, which contains every vertex of each merged
component, so all merged vertices point directly at their root before each `union`, and the forest never exceeds
depth 2. The released code has no such finds (its merge loop only tests roots) and does build depth n-1. The
erratum now says: (a) the cited O(m alpha(n)) justification is wrong for linking by argument order, (b) the O(1)
query claim is true for the printed algorithms because of the depth-2 invariant (to be proved in R31), and (c) it
is false for the released implementation. Severity lowered from major to moderate.
