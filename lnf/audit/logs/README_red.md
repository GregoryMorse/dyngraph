# Certified run transcripts -- reducible manuscript

Each file named below is the unedited stdout transcript of one run quoted in
the reducible manuscript, and every one of them ships in this artifact.
Timings are hardware-dependent and are not expected to reproduce exactly;
every operation/graph/replay **count** is deterministic and must reproduce
digit-for-digit. The drivers named below are packaged in this artifact and
hashed in `MANIFEST.sha256`.

## bench_red_local.log  (paper Table 2)

- Command: `python lnf/audit/bench_red_local.py` (full sweep, n = 100..6400)
- Platform: Windows 11 10.0.26200, CPython 3.14.5, Intel64 Family 6 Model
  183 (Raptor Lake); the environment line is the transcript's first line
- Code state: the working tree committed as `36f8a562` minutes later; the
  packaged driver and implementation files are bit-identical (verify via
  `MANIFEST.sha256`)
- Headline: back-edge-local edits 8.4-27.8x faster than recomputation,
  outer-loop toggles 7.1-9.5x, tree restructuring 0.2-0.7x (slower than
  recomputation, reported as such in the paper)

## bench_red_realcfg.log  (paper Table 3)

- Command: `python lnf/audit/bench_red_realcfg.py` with `CFG_DIR` pointing at
  the full six-binary corpus of the source repository (the artifact bundles
  the redistributable smbd/vsftpd subset only)
- Platform: same Windows machine as above (transcript's first line)
- Code state: as committed in `36f8a562` (same session as above)
- Final counts: 200 CFGs replayed (13 fully reachable, 187 multi-source),
  9,426 insertions accepted, 8 rejected-irreducible (each cross-checked as
  necessary), 5,085 operations oracle-checked per-op, zero divergences

## run_red_artifact_big.log  (paper Table 1, all exhaustive tiers)

- Command: `python lnf/run_red_artifact.py --big`
- Platform: dfe3.elte.hu, AMD EPYC 7542, Linux, CPython 3.12.7 (single
  process; the real-CFG step is skipped there because the corpus directory
  is not present -- it is certified by `bench_red_realcfg.log` above)
- Code state: every module the runner invokes was hashed on the run host
  and is byte-identical to the git blobs of commit `37bfd518` (the packaged
  copies are the same bytes; verify via `MANIFEST.sha256`)
- Wall time: ~5.9 h (n=5 class tier 7,852 s; n=6 labeled tier 11,554 s)
- Contents: arbitrary-order and interleaved suites (63,208 probed
  operations), the 16-case multi-source regression corpus, the exhaustive
  fixed-V labeled suite n<=4 (16+512+65,536 graphs, 46+1,952+261,560
  replays), the full n=5 CFG-isomorphism-class suite (1,014,416 classes,
  4,057,656 replays at n=5), the full n=6 labeled reducible single-source
  suite (2,274,106 graphs, 9,096,316 replays; count reconciled against the
  exact recurrence S(6)), the counting-theory machine checks, and the
  Linux rerun of the local-edit benchmark (informative only; Table 2 timings
  are the Windows transcript above) -- zero failures throughout
