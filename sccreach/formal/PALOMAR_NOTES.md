# Palomar and Comparator notes (R10)

Sources (copies in `palomar_reference/`, untrusted data, fetched 2026-10-13 from PalomarRegistry/PalomarTemplate):
`comparator.json`, `scripts/verify-comparator.sh`, `scripts/validate-formalization.rb`, `formalization.yaml` (schema v0.4), `README.md`, `lakefile.toml`.

- `comparator.json` keys: `challenge_module`, `solution_module`, `theorem_names`, `definition_names`, `permitted_axioms`, `enable_nanoda` (ignored by Palomar;
  `external_kernels` is rejected). Palomar registers the toolchain's bundled kernels `nanoda_bin` and `con-ron` itself.
- The check is `lake comparator --config <json>` from the project's own toolchain (needs v4.35.0-rc2 or later, Linux and `bwrap`). The template
  depends on Mathlib; this project is core-only, so there is no `lake exe cache get`.
- `formalization.yaml` requires: project name/description/authors/Apache-2.0 licence/maintainers, classification (1-2 arXiv ids, 1-8 MSC2020 ids),
  nonempty `sources` with `relationship` in formalizes/adapts/independently-proves/background/other, optional `repository` (thin wrapper needs a 40-char SHA).

Run (R10): Linux server .78, isolated folder `~/codex-sccreach-20261013`, the existing rc3 toolchain `~/dyngraph_enum_formal_20261006/toolchain` on PATH
(not modified), cgroup `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`, config generated like `verify-comparator.sh` (bundled kernels).

Results (`evidence/R10/`):
- toy positive (`comparator_cmp_toy.log`): con-ron, nanoda and the Lean kernel all accept; "Your solution is okay!".
- negative control, statement changed (`comparator_cmp_neg2.log`): `error: Challenge and solution theorem statement do not match: 'SccReach.double_eq'`, exit 1.
- **Caveat** (`comparator_cmp_neg.log`): changing only the body of a definition listed in `definition_names` (`n + n` to `n * 2`, theorem text unchanged)
  was accepted. The Challenge definitions are therefore trusted textually: `tools/gen_challenge.py` copies one verbatim block from `SccReach/Defs.lean`
  into Challenge and Solution and `--check` verifies identity (to be run by the gates in R45).
- Duplicated definitions in Challenge and Solution are accepted by Comparator.

## R44: Challenge and Solution

- `tools/gen_challenge.py --write` builds all three files from the development sources; `--check` (a gate from R45 on) fails unless
  they are exactly the generated text and `Challenge.lean` is within 1000 lines / 100 KiB.
- `Challenge.lean` (811 lines, 42 KB, core only) = the definitions of `Basic/VSet`, `Basic/Digraph`, `Basic/Paths`, `Basic/SCC`,
  `Spec/State`, `Spec/Offline`, `Defs`, `Proof/Dynamic` with every top-level theorem and module comment removed, then 22 headline
  statements in `namespace SccReach.Headline`, each with a plain-language docstring citing the section, page and erratum, ending
  in `sorry`. One entry suffices (no split into two).
- `Solution.lean` imports the development (`public import SccReach`) and proves each statement from it. It declares no
  definitions: the definitions compared by Comparator are the development's constants, whose source text is the Challenge text
  (checked by `--check`). Whether Comparator accepts a Solution that imports a multi-module project is tested in R45 (the R10 toy
  was self-contained).
- `comparator.json`: 17 theorem names, 81 definition names, axioms propext / Quot.sound / Classical.choice.
- `Audit.lean` now imports `Solution` and prints the axioms of every headline theorem: all within the permitted set, no `sorryAx`.

## R45: mechanical gates (server .78, folder `~/codex-sccreach-20261013/full`, cgroup MemoryMax=6G, no swap)

- Fresh extract of `formal/` without `.lake` (tarball sha256 in `evidence/R45/tgz.sha256`), `lake build SccReach Challenge Solution Audit`:
  44-49 jobs, no errors, axioms of the 17 headline theorems within {propext, Classical.choice, Quot.sound}, no `sorryAx`
  (`evidence/R45/r45_build.log`).
- `lake comparator` with the toolchain's bundled kernels (config generated as `verify-comparator.sh` does; `enable_nanoda` replaced
  by `external_kernels`): con-ron accepts 3240 declarations, nanoda accepts, Lean default kernel accepts, "Your solution is okay!"
  (`evidence/R45/r45_comparator.log`). A Solution that imports the whole multi-module development is accepted.
- Lesson: `definition_names` must list only `def`/`abbrev` constants (an `inductive` or `structure` gives "Challenge constant is not
  a definition"); inductives and structures are exported as dependencies of the theorem statements. `gen_challenge.py` now emits 64
  definition names. The R10 caveat stands: definition bodies are trusted through `gen_challenge.py --check`.
- Local gates: `python -I formal/tools/check.py` (module headers, line caps, forbidden tokens, axiom audit) and
  `python -I formal/tools/gen_challenge.py --check` both pass.
