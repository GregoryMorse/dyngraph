# sccreach: Lean formalization of the AMI 2026 SCC and reachability paper

This folder holds the formalization of G. Morse, T. Kozsik, *Fully dynamic strong
connectivity and reachability in digraphs*, Annales Mathematicae et Informaticae 63
(2026) 88–106, doi:10.33039/ami.2026.06.002. The target is the Palomar registry, and
the errata go into a TeX/PDF document.

- **Status:** planning done (R00). Next round: **R01**. See `progress/HANDOFF.md`.
- **Plan:** `PLAN.md` (narrative), `PLAN_ROUNDS.md` (round cards, generated from `ROUND_PLAN.json`).
- **Claims:** `CLAIMS.md` (generated from `claims.json`).
- **Errata:** `errata/ERRATA.md` (generated from `errata/errata.json`); the TeX/PDF are built from R02 on.
- **Rules for agents:** `AGENTS.md`.

Quick checks from the repository root:

```
python -I sccreach/tools/source_manifest.py --verify
python -I sccreach/tools/plan_tool.py --check --render
```
