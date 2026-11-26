# Dynamic LexBFS code and benchmark supplement

This archive contains the Python prototype, correctness tests, exhaustive
test checkpoints, frozen timing records and the scripts that reproduce the
five manuscript table bodies. See [the prototype contract](SPEC.md) for the
input and update interfaces. The Lean 4.35.0-rc3 proofs are in separate
source-only Palomar packages.

`SUPPLEMENT_MANIFEST.json` gives the source commit, every packaged file's
SHA-256, the five expected table hashes and the release status. The raw
records are identified individually even though they are not tracked in
the source commit. The archive is a local review candidate until a public
release and its exact commit and archive hash are pinned.

From the extracted archive root, run:

    python -B bfs/replay_public_supplement.py

That command verifies the packaged hashes and all 17 exhaustive test
checkpoints. It runs the tree, adjacency and insertion regressions and
repeats the 94,184-update boundary test. It checks the recorded fringe
operation counts and ratio summaries. It then reconstructs summaries,
workload reachability and drift from all 443 timing records and checks the
hashes of the five tables it generates under a local `bfs_paper/` directory.

The fringe records are in `bfs/verification/fringe_214/`, alongside the
counter definitions, ratio summary and scatter plot. To trace the
current prototype again, run `python -B bfs/check_fringe_scale.py --output fringe_run`.
Run `python -B bfs/analyze_fringe_scale.py fringe_run` to recompute the ratios
and `python -B bfs/plot_fringe_scale.py fringe_run` with Matplotlib to draw
the scatter plot.

To rerun the full 22,151,168-state test campaign, choose a new output
directory and run:

    python -B bfs/run_exhaustive_updates.py --output exhaustive_results --workers 4

This separate run can take several minutes. The campaign covers all
labelled loopless five-vertex graphs for single edits and four-vertex
graphs for ordered update pairs, with fixed root 1 and the initial order
chosen by the static builder. Use `bfs/run_bench.py` for a new timing
campaign. New measurements require new tables and a new receipt.

The historical `bfs/make_bfs_artifact.py` packager targets the earlier Lean
4.33.1 adapter evidence. Its frozen source checks do not certify this
current supplement. The current builder is `bfs/make_current_supplement.py`.
