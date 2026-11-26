"""One-command reproduction of every number in the reducible manuscript
(lnf_paper/reducibleloopnestingforest.tex). Run from anywhere:
    python lnf/run_red_artifact.py [--big]
--big additionally runs the largest benchmark sizes quoted in the paper
(slower). Real-CFG steps run automatically when the corpus directory exists
(default ../cfgs relative to this file's parent; override with CFG_DIR).
"""
import os as _os, sys as _sys, time
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE), _os.path.join(_os.path.dirname(_HERE), "lnf", "audit")):
  if _p not in _sys.path: _sys.path.insert(0, _p)

BIG = "--big" in _sys.argv

def section(title):
  print("\n" + "=" * 72 + "\n" + title + "\n" + "=" * 72, flush=True)

def main():
  import lnf_verify as v
  import lnf_bench

  section("Correctness suites (paper Table 1): dedicated reducible-only drivers")
  t0 = time.time()
  o = v.verify_dyn_reducible_lnf_ordered(None, iterations=1000, nodes=10, nedges=20, seed=0)
  print("arbitrary-order deletions: %d insertions, %d deletions oracle-checked, %d probes rejected (%.1fs)"
        % (o[0], o[2], o[1], time.time() - t0))
  t0 = time.time()
  o = v.verify_dyn_reducible_lnf_interleaved(None, seeds=100, steps=300, maxnodes=9, seed0=0)
  print("interleaved updates:       %d insertions, %d deletions oracle-checked, %d probes rejected (%.1fs)"
        % (o[0], o[2], o[1], time.time() - t0))

  section("Multi-source regression corpus (paper Section 2): all cases PASS")
  import model_boundary
  model_boundary.main()

  section("Exhaustive small-n suite: EVERY labeled digraph, n<=4, both pipelines")
  import exhaustive_small
  for n in (2, 3, 4):
    exhaustive_small.main(n)

  section("Exhaustive CFG-class suite: every CFG up to isomorphism, both pipelines")
  #full loopy family at n=5 (1,014,416 classes, the paper number) only with --big
  #(roughly an hour and a half); the default replays the complete loopy families
  #n<=4 and the complete self-loop-free family at n=5 (32,404 classes)
  import exhaustive_noniso
  exhaustive_noniso.validate_t1t2(3)
  for n in (2, 3, 4):
    exhaustive_noniso.main(n)
  exhaustive_noniso.main(5, loops=BIG)

  section("Exhaustive labeled reducible single-source suite (paper enumeration section)")
  #the n=6 family (S(6)=2,274,106 graphs, ~9.1M replays, a few hours) only
  #with --big; the default replays every graph through n=5 (S(5)=12,717)
  import exhaustive_labeled_red
  for n in (4, 5) + ((6,) if BIG else ()):
    exhaustive_labeled_red.main(n)

  section("Reducible counting theory (paper enumeration section): machine checks")
  #labeled recurrences, equivariant unlabeled formulas, election reducibility,
  #oracle cross-validation -- the 60+ checks backing the sequence table
  import graph_enum
  graph_enum.verify_graph_enum(verbose=False)
  print("verify_graph_enum: all checks passed")

  section("Local-edit benchmark (paper Table 2): dynamic vs recompute, nested-loop chains")
  import bench_red_local
  for n in ((100, 400, 1600, 6400) if BIG else (100, 400, 1600)):
    bench_red_local.run(n)

  section("Adversarial quadratic family (paper Section 8.4)")
  lnf_bench.bench_ramalingam([100, 200, 400] + ([800] if BIG else []))

  cfg_dir = _os.environ.get("CFG_DIR", _os.path.join(_os.path.dirname(_HERE), "cfgs"))
  if _os.path.isdir(cfg_dir):
    section("Real CFGs (paper Table 3): replay + back-edge toggles")
    import bench_red_realcfg
    bench_red_realcfg.main()
  else:
    section("Real CFGs: corpus directory not found (%s) -- skipped; set CFG_DIR" % cfg_dir)

  print("\nAll reducible-artifact reproductions completed.")

if __name__ == "__main__":
  main()
