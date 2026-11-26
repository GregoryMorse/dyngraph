# Fidelity and vacuity audit of the headline statements (R47)

**Independence.** The plan asks for a fresh agent that reads only `Challenge.lean`, `formalization.yaml` and the published paper.
This audit was performed in the session that built the development (no sub-agent was launched), so it is a careful self-audit,
not an independent one. The method is the one prescribed: read `formal/Challenge.lean` (811 lines, regenerated after this audit)
as the only specification, judge each statement against the claim or correction it cites, and prove non-vacuity witnesses where
a statement is conditional. An independent re-audit by a fresh agent or a human is still recommended before submission and is
listed as a user decision.

## Verdicts

| Headline | Cites | Fidelity | Non-vacuity |
|---|---|---|---|
| `query_correct` | Sec. 3 query, E09 | The query is `find(y) in reach[find(x)]`; the conclusion is `Reaches`, paths of length at least one, as E09 requires. Faithful. | `inv_exists`: every graph has a valid state. |
| `add_correct`, `add_exists` | Alg. 1, E04 | `AddRun` transcribes lines 1-17; the premise is a valid state of `G0`, the run is on `G0.insertEdge x y`. Holds for both `literal` and `fixed` variants (the printed one is slow, not wrong). Faithful. | `add_exists` gives a run for every valid state. |
| `remove_correct`, `remove_exists` | Alg. 2, E01-E03, E10 | `RemoveRunFix` is the corrected algorithm (F1-F5 of `TRANSCRIPTION.md`); the oracle premise is `Oracle.Good`. The statement formalizes the CORRECTED algorithm, as the docstring says. | `simpleOracle_good`; `remove_exists`. |
| `simpleOracle_good` | E10 | Shows that the contract `Oracle.Good` (one root per component of the subgraph, its members, its sub-reach sets) is satisfiable. The contract is the audited reading of `nuutilaReachSCC`. | Is itself the witness. |
| `add_cost_le`, `add_visits_le`, `remove_cost_le` | Sec. 4, E04, E05 | Bounds in the frozen cost model of `doc/COST_MODEL.md` (unit costs for scan, finds, union and difference elements, closure); they are upper bounds on `Cost.total` of any run, with explicit constants. The paper's O(.) claims are not stated asymptotically; the constants (8, 16) are the corrected statements. | Runs exist (`add_exists`, `remove_exists`). |
| `literal_add_exponential` | E04 | Existential: a valid state and a literal run with exactly `2^(k+1) - 1` visits. | By construction. |
| `deletion_not_linear` | E05 | Existential family: a good oracle gives a run for every `k`, and every run costs more than `C (m + n^2)`. Holds in the cost model (a union of sets costs the size of the sets). | Includes the existence of runs for all good oracles; `simpleOracle_good` shows good oracles exist. |
| `literal_remove_stuck`, `remove_without_propagation_invalid`, `remove_seed_new_invalid` | E01, E02, E03 | Conditional refutations. | **Finding F1**, below, resolved by the `*_instance` headlines. |
| `literal_remove_stuck_instance`, `min_remove_invalid_instance`, `seedNew_remove_invalid_instance` | E01-E03 | Existential: a graph, a good oracle, a valid state, a split deletion; no run of the printed algorithm; a run of the `min` variant exists and every run is invalid; every run of the `seedNew` variant is invalid (existence of a `seedNew` run is not claimed). | By construction. |
| `query_reflexive_reading_fails` | E09 | Existential. | By construction. |
| `not_literallyTrivial` | E08 | `LiterallyTrivial` is the literal reading (no self-loop and no `y` with `x ->* y ->* x`, reflexive paths); the statement says no vertex satisfies it. | Universal statement about a definition, no hypotheses. |
| `dynamic_prefix_inv` | headline of Sec. 3-4 | After every prefix of an update sequence from the empty graph the state is valid and queries are correct. | **Finding F3**, resolved by `dynamic_run_exists`. |

## Findings

- **F1 (vacuity, resolved).** The three refutations E01-E03 assume facts about the oracle answer (`roots.card <> 1`, a root in
  a given component). Nothing in the headline showed the premises are satisfiable together with a good oracle and a valid state.
  Resolved in `SccReach/Proof/RefuteWitness.lean`: for the verified `simpleOracle` and the canonical valid state, the premises
  hold on the E02 and E03 graphs, and a `min` run exists. The general lemma `roots_card_ne_one_of_split` shows that every good
  oracle satisfies them. Headlines `*_instance`.
- **F2 (vacuity, resolved).** No headline showed that `Inv G st` is satisfiable. Resolved by `inv_exists`
  (`offline_inv`).
- **F3 (vacuity, resolved).** `dynamic_prefix_inv` is conditional on a run; `dynamic_run_exists` shows runs exist for every
  update sequence and every good oracle.

## Limitations recorded (not defects of the statements)

- **L1.** Cost statements are in the project's own cost model (R32). A different model (word-parallel bitsets, hash tables)
  changes constants and could change the lower bound of E05; the model and its justification are in `doc/COST_MODEL.md`.
  Update (X18): the oracle is no longer only a stipulated contract cost for the released deletion and decremental batch: the work of the
  repaired Nuutila machine is proved (`Nuutila.nuutila_work_le`, `Complexity.removeEdgeFix_cost_machine`) and the whole decremental batch
  costs `b(n+3) + 11n + 6n^2 + (4n+6)m` (`DecRunBC.cost_le`). The released Nuutila loop was quadratic (E29) and the repository source is fixed.
  Update (X11-X15): the model now charges the union-find work and the reverse index explicitly (`ufu`, `unm`, `rops`);
  `dynamic_uf_time` bounds the total of a dynamic run including the union-find nodes visited, using the amortized
  inverse-Ackermann theorem `RUF.Run.total_cost`; `dynamic_time_tau` gives the bound for a per-element set cost. The
  oracle's cost remains the stipulated `closureCost` (the contract cost of Nuutila's algorithm); the released inner loop
  is slower than that (D11 in `audit/IMPLEMENTATION_DIVERGENCE.md`, `Nuutila.mergeLoopC_quadratic`).
- **L2.** `seedNew_remove_invalid_instance` does not show a run of the `seedNew` variant exists. The variant is a hypothetical
  reading of the prose of Appendix A, so a stuck variant would equally refute it.
- **L3.** The union-find is an abstract root map in the correctness statements. The concrete structure is proved to refine it
  (`UnionFind`, `RankUF`), and its amortized cost is proved (X11, `unionfind_amortized`, `dynamic_uf_time`, both in the Challenge).
- **L4.** The oracle is an abstract specification in the headline statements. Update (X03, X07): the released iterative Nuutila loop is
  transcribed as a small-step machine, proved to halt and to equal the recursive model for every key order, and to meet the oracle
  contract (`nuutilaOracle_good`, `Nuutila.IterRun.unique`). The union-find has a concrete rank refinement (X05, `RankUF`).
- **L5.** `AddRun` and `RemoveRun` are relations, so a theorem about all runs says nothing about which run the released code
  takes. Update (X01-X09): the released insertion, single-edge deletion (`DecRunM.correct/exists`, worklist and memoised-DFS
  machines) and decremental batch (`DecRunB.correct/exists`) are transcribed as relations/machines and proved correct and total;
  the released incremental batch is incorrect (E28) and its minimal repair (repository `sccreach.py`, X19) is proved correct, total and costed (`IncRunB.correct`, `IncRunBC.cost_le`). **Remaining trust gap (L7):** the transcription of the Python text into Lean is
  by hand; E12/E13 differential tests (1.05M updates) and `audit/IMPLEMENTATION_DIVERGENCE.md` cover that step, non-formally.
- **L6.** The definitions copied into `Challenge.lean` are checked textually (`tools/gen_challenge.py --check`) because
  Comparator accepted a changed definition body in the R10 negative control. Update (X10): `formal/tools/DefMatch.lean` loads the
  compiled `Challenge` and `SccReach` environments and checks that every non-theorem constant has the same type and value
  (structural kernel-term equality); evidence in `evidence/X10`.

No unresolved finding remains; L1 (cost model, with the oracle cost stipulated), L2 and L7 are limits, not defects; the inverse-Ackermann bound is now proved (X11).
