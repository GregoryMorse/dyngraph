# Formalization plan: *Fully dynamic strong connectivity and reachability in digraphs*

G. Morse, T. Kozsik. *Annales Mathematicae et Informaticae* 63 (2026) 88–106,
doi:[10.33039/ami.2026.06.002](https://doi.org/10.33039/ami.2026.06.002)
(record: <https://publikacio.uni-eszterhazy.hu/9297/>).

This file explains the plan. The executable round cards are in
[`ROUND_PLAN.json`](ROUND_PLAN.json) and rendered in [`PLAN_ROUNDS.md`](PLAN_ROUNDS.md).
The claim inventory is [`CLAIMS.md`](CLAIMS.md) and the errata ledger is
[`errata/ERRATA.md`](errata/ERRATA.md). Agents follow [`AGENTS.md`](AGENTS.md).

## 1. Target and definition of done

The target is the **published** version (`source/published/88_106.pdf`). Its LaTeX
source (`source/journal_tex/…final.tex`) is used for exact wording. The pre-journal
`reference/` TeX that was supplied is reference only.

The work is **closed** when all of the following hold:

1. **Every claim** in `claims.json` (130 at planning time, completed in R01) has a
   terminal status:
   - `proved`: a Lean theorem states the claim as printed.
   - `proved-corrected`: a Lean theorem refutes the printed reading and another proves the corrected statement.
   - `refuted-with-correction`: a Lean counterexample, with the correction recorded in the errata.
   - `audited`: cited-literature and empirical claims, with the sources or data checked.
   - `classified-informal`: opinions, heuristics and motivation, each with a one-line rationale.
2. **Every erratum** is `confirmed-lean`, `confirmed-audit`, `rejected` or `merged`;
   no candidates remain. The errata are typeset in `errata/sccreach_errata.tex/.pdf`.
3. **The Lean development** builds with `leanprover/lean4:v4.35.0-rc3`. It has no
   `sorry` outside `Challenge.lean` and uses only the axioms `propext`,
   `Classical.choice` and `Quot.sound`. It has no `native_decide`, and every file
   starts with `module`. Comparator passes on Challenge/Solution, and the
   standalone export builds from a clean clone.
4. **An independent audit** (R47) finds the headline statements faithful and non-vacuous.

Empirical timings and statements about other papers cannot be "formalized" in Lean.
They are closed by audit, which is the honest maximum for those claims.

## 2. What the planning read already found

The plan changes because the printed pseudocode is not fully correct. The main
candidates are listed below; all 25 are in [`errata/ERRATA.md`](errata/ERRATA.md).
Those marked *prechecked* were reproduced by a scratch model in `evidence/planning/`,
which is not admissible evidence.

| ID | Severity | Finding |
|---|---|---|
| E01 | major | Algorithm 2, line 13 chooses from `P`, which is empty in the split branch. The loop is undefined. *(prechecked)* |
| E02 | major | Even with line 13 repaired, the split branch never seeds the back-propagation, so ancestors keep stale reachability. The paper's own Appendix A deletion is a counterexample: component 2 still reaches 3, 4, 9. *(prechecked)* |
| E03 | major | Seeding the propagation with the new sub-components, as the Appendix A prose suggests, deletes their own members. The correct seed is the external predecessors of the old SCC. |
| E04 | major | Lines 17 and 24 test a *vertex* against a set of *roots*. Roots are revisited, exponentially often in the worst case (2^(k+1)−1 visits on 4k+2 vertices), so "each root visited at most once" is false. Algorithm 1 stays correct. *(prechecked)* |
| E05 | major | The deletion bound O(m+n²) fails for the algorithm as specified: line 23's union over successor reach sets costs Θ(n·m) on a layered family. The likely corrected bound is O(n·m + n²). |
| E07 | major | Union–find with linking by argument order does not give O(α(n)) (Tarjan–van Leeuwen), and a single find can cost Θ(n). So "O(1) queries" needs a root array or union by rank. |
| E08–E10 | moderate | The trivial-SCC definition is unsatisfiable as written. The reachability maintained is the transitive (not reflexive) closure. The `nuutilaReachSCC` contract is unspecified. |
| E12–E13 | moderate | The complexity text and the Appendix A prose describe the released `sccreach.py` (`reachFrom`), which differs from the printed Algorithm 2. |
| E14, E24 | minor | Figure 3 omits the edge 1→3. Figure 1's data contradicts "the incremental was slower than a single offline computation in all cases" for n ≤ 5. *(E24 prechecked)* |

**Consequence for the plan.** Both algorithms are transcribed *literally* in Lean.
The literal Algorithm 2 is refuted by theorems, and *minimally corrected* versions are
proved. The complexity claims are proved or refuted in one frozen cost model. Every
correction becomes an errata entry backed by named Lean theorems.

## 3. Approach

1. **P0. Provenance and ledgers (R00–R02).** Immutable, hashed sources; a complete claim
   inventory anchored to published pages; an errata pipeline from JSON to TeX to PDF.
2. **P1. Falsify before proving (R03–R08).** An independent Python reference model,
   exhaustive tests on all digraphs with n ≤ 4, and differential tests of the released
   `sccreach.py`. Adversarial cost families, and audits of the figures, citations and
   empirical claims. This is cheap and settles which statements to prove and which to refute.
3. **P2. Lean infrastructure (R09–R11).** A Palomar-shaped, core-only project; a
   compliance checker; a toy Comparator run with a negative control; the bitmask vertex-set
   layer, with a kernel-evaluation spike sized to Appendix A.
4. **P3. Specification and graph theory (R12–R18).** Paths, SCCs, the maintained-state
   invariant, query correctness, and the insertion and deletion lemmas, all independent of
   the algorithms. Processing orders: the selection rule and DFS reverse postorder.
5. **P4–P5. The algorithms (R19–R29).** Literal transcriptions with line-number comments.
   Correctness of Algorithm 1 for every choice function; refutation of the printed
   Algorithm 2; the oracle contract with a verified oracle; correctness of corrected Algorithm 2.
6. **P6. Fully dynamic theorem (R30–R31).** Any finite update sequence from the empty
   graph keeps the invariant, every query is correct, and the answers do not depend on
   choices or roots. Union–find refinement.
7. **P7. Complexity and space (R32–R38).** A frozen cost model; upper bounds for the
   corrected algorithms; lower-bound families refuting the printed bounds; space extremes.
8. **P8. Appendices (R39–R42).** Appendix A by evaluation; the batching lemmas and
   counterexamples of Appendix B; Appendix C and the remaining introductory claims.
9. **P9. Closure and release (R43–R49).** Coverage closure; Challenge and Solution;
   Comparator and the mechanical gates; `formalization.yaml`; an independent fidelity
   audit; the final errata PDF; a standalone export. The plan then **stops for user decisions**.

Optional rounds X01–X06 run only on request. They port and verify the released Python
implementation and Nuutila's algorithm, and formalize the union-by-rank O(α(n)) bound.

## 4. Binding design decisions

A round may change one of these only by recording the reason in
`formal/LEAN_NOTES.md`. A change of dependencies needs user approval.

- **Toolchain** `leanprover/lean4:v4.35.0-rc3`. This is the user's mandated version, and
  Palomar needs v4.35.0-rc2 or later for `lake comparator`.
- **Lean core only, no Mathlib.** This follows the precedent of `enum_paper/formal`, which
  has no packages and runs Lean with `-M 768 -j 1`, and keeps local work under 2 GB.
  Palomar accepts Challenge imports from Lean core.
- **Every `.lean` file starts with `module`.** Definitions used in statements are
  `@[expose] public`.
- **Representation.** Vertices are `Fin n`. Vertex sets are `Nat` bitmasks, because the
  kernel accelerates `land`, `lor` and `testBit`, which makes `decide` on the 10-vertex
  Appendix A practical. The graph is stored as successor masks. R11 confirms this by
  measurement before anything depends on it.
- **Semantics.** `reach[r]` contains exactly the vertices reachable from the component by
  paths of length ≥ 1 (E09). `Nontrivial v :≡ Reaches v v` (E08).
- **Faithfulness.**
  - Each algorithm is a literal transcription, with one comment per printed line, and
    returns `(State, Cost)`.
  - "remove some" and "any of" are a choice-function argument. Correctness is proved
    for all valid choices; lower bounds exhibit one choice.
  - The literal Algorithm 2 returns `Option`, with `none` when a choice set is empty.
  - Corrections are minimal, named (F1–F5), and each tied to an erratum.
- **Subroutine.** `nuutilaReachSCC` is an oracle argument with an explicit contract (E10).
  A verified simple oracle makes the headline theorems unconditional. Verifying the
  released Nuutila port is optional (X03).
- **Union–find.** Proofs use the abstract root map. The concrete structure (path
  compression, linking by argument order, `unmerge`) is proved to refine it in R31.
  O(1) query bounds are stated for a root array (E07).
- **Cost model.** Unit costs for component visits, adjacency entries scanned, set
  elements touched, membership probes and find steps. It is drafted from measurements in
  R05, frozen in R32, and documented against the paper's own accounting in `doc/COST_MODEL.md`.
- **Single source for the Challenge.** `SccReach/Defs.lean` holds every definition that a
  headline statement mentions. `tools/gen_challenge.py` copies them verbatim into
  `Challenge.lean`, together with the statements and their `sorry`.
- **A standalone export is mandatory.** Palomar checks every `.lean` file in the submitted
  repository: `module` headers, and at most 10,000 lines per file. `dyngraph` contains
  non-module Lean files and a 2.5 MB `Audit.lean`. So R49 exports `sccreach/formal` as its
  own repository root.

## 5. Phase overview

| Phase | Rounds | Outcome |
|---|---|---|
| P0 Provenance and ledgers | R00–R02 | Hashed sources; complete claim inventory; errata PDF pipeline |
| P1 Computational falsification | R03–R08 | Reference model; exhaustive and differential tests; cost families; figure, citation and empirical audits |
| P2 Lean infrastructure | R09–R11 | Compliant scaffold; Comparator spike; vertex-set layer |
| P3 Specification | R12–R18 | Graph and SCC theory; invariant; query correctness; update lemmas; orders |
| P4 Algorithm 1 | R19–R22 | Literal correctness; corrected visits |
| P5 Algorithm 2 | R23–R29 | Literal refuted; oracle; corrected version proved |
| P6 Dynamic + UF | R30–R31 | Headline theorem; determinism; union–find refinement |
| P7 Complexity | R32–R38 | Cost model; upper and lower bounds; space |
| P8 Appendices | R39–R42 | Appendix A by evaluation; batching; Appendix C; introduction |
| P9 Closure and release | R43–R49 | Coverage; Palomar surface; gates; audit; errata PDF; export |
| PX Optional | X01–X06 | Implementation ports; Nuutila; union by rank; closure reduction |

## 6. Round protocol (summary)

One agent session runs one round. It starts from `progress/HANDOFF.md` and the card of
`current_round`, does only that step, and runs the round's gate. It then updates the
ledgers and rewrites the handoff.

A round that turns out too large is **split** into `R21a`, `R21b`, and so on, recorded in
the plan; it is never silently shortened. Rounds are never merged, and mandatory rounds are
never dropped. A failed gate leaves the round open, with the blocker recorded. The full
rules are in [`AGENTS.md`](AGENTS.md).

## 7. Evidence levels and the errata document

| Level | Produced by | Counts for |
|---|---|---|
| planning precheck | `evidence/planning` | Nothing; it only prioritizes |
| computational | `ref/` Python (R03–R05) | Erratum `confirmed-computational` (interim) |
| audit | citation, empirical and figure audits (R06–R08) | `confirmed-audit`; claims of class CITED or EMPIRICAL |
| Lean | built theorem passing `check.py` | `confirmed-lean`; `proved` and `proved-corrected` claims |

`errata/errata.json` is the single source of the errata. `tools/plan_tool.py` renders
`errata/ERRATA.md`. From R02, `tools/render_errata.py` renders `errata/sccreach_errata.tex`
and builds the PDF.

The main body of the PDF lists only confirmed errata; candidates appear in an
"Under investigation" appendix until R48. The final PDF (R48) gives, for each erratum:

- the page, algorithm line and printed text;
- the problem and the correction;
- the Lean theorem names (or audit file) that confirm it, and the hash of the formal tree.

Its appendix typesets the corrected Algorithms 1–2, matching the Lean definitions.

## 8. Palomar requirements and how they are met

The sources are [How to submit](https://palomar-registry.org/how-to-submit),
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) and its
`formalization.yaml` v0.4. R10 re-reads them, because the policy may have changed.

| Requirement | Plan |
|---|---|
| Public repository at a pinned commit; one licence at the root | Standalone export (R49); licence is a user decision |
| `lean-toolchain` ≥ v4.35.0-rc2 (`lake comparator`) | v4.35.0-rc3 |
| Every `.lean` file uses `module`; ≤ 10,000 lines per file | `check.py` (R09) |
| `Challenge.lean` ≤ 1000 lines / 100 KiB (recommended 300 / 32 KiB) | Generated, target ≤ 600 lines; split into two entries if needed (R44) |
| Challenge imports only Lean core or allowlisted Mathlib | Core only |
| Solution axioms ⊆ {propext, Classical.choice, Quot.sound}; no `sorry` or `native_decide` | `check.py` axiom audit; `decide` only |
| `comparator.json` names every compared theorem and definition | R44; schema learned on a toy in R10 |
| `formalization.yaml` (project, sources, automation, fidelity, review, alignment) | R46, alignment generated from `claims.json` |
| Plain-language account, fidelity gaps, AI role | Challenge docstrings, README, `fidelity.divergences` listing every correction |
| Comparator + nanoda replay pass | R45 (server if memory requires) |

Palomar's model-based check compares the informal description with the formal statement.
Corrected theorems must therefore say plainly that they formalize the *corrected*
algorithm, and name the Lean theorem that refutes the printed one.

## 9. Resources

Local work stays below 2 GB and runs **one job at a time** through
`lnf/formal/tools/memory_exec.py` (1.25 GB commit cap); it is never bypassed.

Intensive work goes to `157.181.172.111` or `157.181.172.78` only, under these conditions:

- at most 8 GB aggregate for proof work;
- an isolated folder and a verified process-tree cap;
- logs and evidence fetched back each round.

`.79` and `.80` are never used. The core-only design should keep almost every round local.

## 10. Risks and mitigations

| Risk | Mitigation |
|---|---|
| Challenge too large (definitions of two literal and two corrected algorithms, the cost model and union–find) | Budget tracked from R19; algorithms return their cost, so there is no duplicate instrumented copy; fall back to two Palomar entries |
| Kernel `decide` too slow for Appendix A | R11 spike before any dependency; bitmask sets; fall back to proofs by `simp`/structural lemmas |
| Module-system friction (expose, private) | R09 spike; findings in `LEAN_NOTES.md` |
| Comparator semantics for duplicated definitions unclear | R10 toy with a negative control, before content |
| Termination of the literal loops (revisits) | Fuel plus adequacy theorem with weight (n+1)^depth |
| Cost-model fidelity disputed by a reviewer | Model drafted from measurements (R05); each unit justified against the paper's text (R32); lower bounds use the paper's own operations |
| A predicted erratum is wrong | It is set to `rejected` with the reason, and the claim is proved as stated; nothing is reported before confirmation |
| Palomar policy changes | Re-read the policy at R10 and R45 |

## 11. Decisions needed from the user

None of these blocks R01–R43.

1. **Licence** for the export (the template uses Apache-2.0) and the **repository name or owner**.
2. **Optional rounds X01–X06.** Port and verify the released `sccreach.py`, Nuutila, and union by rank.
3. **Co-author.** `formalization.yaml` asks for `author_endorsement`; decide whether T. Kozsik is consulted.
4. **External actions.** Palomar submission, a public push, and sending the errata to the
   journal happen only on explicit approval (stop at R49).

## 12. File map

```
sccreach/
  PLAN.md              this file
  PLAN_ROUNDS.md       generated round cards (from ROUND_PLAN.json)
  ROUND_PLAN.json      rounds, gates, dependencies, current_round   (source of truth)
  claims.json          claim inventory                              (source of truth)
  CLAIMS.md            generated view
  AGENTS.md            rules for agents working here
  README.md            orientation
  source/              immutable snapshot + SOURCES.json (hashes)
  errata/              errata.json (truth), ERRATA.md (generated), .tex/.pdf from R02
  evidence/            per-round evidence; planning/ prechecks (non-admissible)
  progress/            HANDOFF.md (short state card), LOG.md (append-only)
  tools/               source_manifest.py, plan_tool.py (+ render_errata.py, export.py later)
  ref/  audit/  doc/   created by R03-R08 / R32
  formal/              Lean project, created in R09
```

## Fidelity policy (added 2026-10-12)

Corrections to the paper are minimal, and the released implementation is the ground truth for the
authors' intent (see `AGENTS.md`). Lean theorems about the printed algorithms remain about the
printed algorithms; the corrected variants are the smallest changes that make the theorems true.
