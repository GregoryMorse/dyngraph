# Cost model (draft, R05; frozen in R32)

Unit costs, all counted by `ref/cost.py` on instrumented copies of the algorithms:

| Counter | Counts | Paper's phrase it stands for |
|---|---|---|
| visits | component visits of the propagation loops (Alg. 1 lines 14-17, Alg. 2 lines 21-25) | "visited ... a maximum of one time", "two visits" (Section 4) |
| scan | adjacency entries read in `pred`/`succ` | "visiting all predecessor nodes", O(m+n) traversals |
| finds | `lp.find` calls (each call is 1 unit here; find steps are measured separately in F5) | "O(1) queries", "O(m alpha(n))" |
| union | elements touched by `A <- A U B` (cost \|B\|) | "set union operations" |
| diff | elements touched by set subtraction (cost \|A\|, or \|R\| when forming `R \ U`) | "set subtraction operations" |
| closure | elements touched by a set-union transitive closure of the split SCC, the cost of `nuutilaReachSCC` under the contract "returns subscc and subreach" | "the time complexity of Nuutila's algorithm", O(n^2) union operations when building reach |

Total cost = scan + finds + union + diff + closure. The choice of unit (elements touched, not set
operations) is what makes the claims comparable: with hash sets an operation on a set of size s costs
about s, so "n^2/4 set union operations" (COR-19) means n^2/4 elements.

The corrected Algorithm 2 is the model's `fixed` variant. Nuutila is an oracle; its cost enters only
through `closure`.

Open decisions for R32: whether the Lean model counts elements (as here) or abstract operations, and
whether `find` is charged its path length (needed for E07) or 1.
