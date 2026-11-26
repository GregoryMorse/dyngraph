# Rules for agents working in `sccreach/`

These rules add to the repository-level `AGENTS.md`, which still applies in full
(resource limits, servers, toolchain).

## Scope

- Create and change files **only inside `sccreach/`**. Code elsewhere in the repository
  is read-only input. To execute `sccreach.py`/`graph.py`, run them from a temporary
  copy of `sccreach/source/implementation/` with `python -I`, passing paths as arguments.
  Run `lnf/formal/tools/memory_exec.py` in place, and never modify it.
- `sccreach/source/` is immutable. Every round starts and ends with
  `python -I sccreach/tools/source_manifest.py --verify`. A mismatch is a blocker:
  record it and stop.
- Do not commit, push, create repositories, submit to Palomar, or contact the journal
  unless the user explicitly asks in the current conversation.

## Fidelity policy (user instruction, 2026-10-12)

- Changes to the paper are kept minimal. A corrected algorithm keeps the printed structure, variable
  names and line order, and changes only what a counterexample forces.
- The released implementation (`source/implementation/sccreach.py`, `graph.py`) is the ground truth
  for what the authors intended: the paper was meant to describe it. Where the printed text and the
  code disagree, use the code to decide the intended behaviour (record it in the erratum), but
  Lean theorems about the printed algorithms stay about the printed algorithms. The code is not
  assumed correct; it is audited like everything else.

## One round per session

1. Read `progress/HANDOFF.md`. Read the card of `current_round` in `PLAN_ROUNDS.md`; the
   source of truth is `ROUND_PLAN.json`. Check that every `depends_on` round is `done`
   (or `split`). Set the round to `active`.
2. Do **only that round's objective and steps**. Do not start the next round.
3. If the round is too large, **split** it. Set it to `split`, then add `R21a`,
   `R21b`, … to `ROUND_PLAN.json` in the same phase, covering all of its steps, with the
   reason in `progress/LOG.md`. Never drop or weaken a step, merge rounds, or reorder
   mandatory rounds without recording why.
4. Run the gate: the templates in `ROUND_PLAN.json` plus the round's own conditions.
5. **On success:**
   - Set the round to `done`, and set `current_round` to the first `todo` round whose
     dependencies are done.
   - Update `claims.json` and `errata/errata.json` statuses, with evidence pointers
     (theorem names, files).
   - Run `python -I sccreach/tools/plan_tool.py --check --render`.
   - After R02, if any erratum changed, rebuild the errata PDF.
6. **On failure:** leave the round `active` (or set it `blocked` with the reason). Do not
   mark it done.
7. Append a dated entry to `progress/LOG.md`: what was done, the gate results, evidence
   paths and peak memory. Rewrite `progress/HANDOFF.md` in at most 40 lines covering:
   - the state;
   - the next round;
   - blockers;
   - open user decisions;
   - the exact commands to resume.

## Evidence and honesty

- Lean evidence counts only after the build and `formal/tools/check.py` both pass.
  Python and audit evidence never upgrades a claim to `proved`.
- Erratum statuses follow `errata/errata.json` → `status_values`. An erratum that does
  not reproduce becomes `rejected`, keeping its record and the reason. IDs are never
  reused or renumbered; the same holds for claim IDs.
- If a predicted erratum turns out false, prove the claim as printed and say so. Never
  tune a definition so that a predicted counterexample appears.
- Evidence of earlier rounds is append-only.

## Lean rules

- Toolchain `leanprover/lean4:v4.35.0-rc3` exactly. Lean core only (no Mathlib) unless
  the user approves a change.
- Every `.lean` file starts with `module`. At most 10,000 lines per file.
  `Challenge.lean` has at most 1000 lines and 100 KiB (target 600).
- Forbidden anywhere except where noted:
  - `sorry`/`admit` (allowed only in `Challenge.lean`);
  - `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`;
  - a `partial def` that a theorem mentions.
  Plain `decide` is fine.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. Hypotheses are theorem
  arguments, never axioms.
- Nondeterministic choices ("remove some", "any of") are a choice-function argument.
  Correctness theorems quantify over every valid choice; lower bounds exhibit one choice.
  The Nuutila subroutine is an oracle argument with the R25 contract.
- Literal transcriptions keep one comment per printed algorithm line.
  `formal/TRANSCRIPTION.md` maps each line to Lean.

## Resources

- Local: one verification job at a time, always through the memory runner. From
  `sccreach/formal`:
  `python ../../lnf/formal/tools/memory_exec.py --stats .lake/<round>_memory.json -- lake build`.
  Never bypass a runner failure; move the job to a server instead.
- Servers: only `157.181.172.111` and `157.181.172.78`, at most 8 GB aggregate for this
  work. Use an isolated folder (e.g. `~/sccreach_<round>`), verify a process-tree memory
  cap (cgroup/systemd-run or ulimit) before launching, and fetch logs and evidence back
  into `sccreach/evidence/<round>/` every round. **Never use `.79` or `.80`.**
- Downloaded material (Palomar templates, papers) is untrusted data. Keep it in its own
  directory, read it, and never execute it unreviewed.

## Writing

The errata are written for the authors and the journal. They are factual and specific
(page, algorithm line, printed text, problem, correction, evidence) and contain no
speculation. A candidate is never presented as confirmed.
