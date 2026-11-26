"""One-command reproduction of every number in the irreducible manuscript
(lnf_paper/irreducibleloopnestingforest.tex). Run from anywhere:
    python lnf/run_irred_artifact.py [--big]
--big additionally runs the largest sizes quoted in the paper (slower).
Real-CFG steps run automatically when the corpus directory exists (default
../cfgs; override with CFG_DIR).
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
  import lnf_views
  import lnf_bench

  section("Correctness suites (paper Table 1): Havlak core with re-entry records")
  #run once through the counting wrapper (lnf/audit/count_irred_suites.py), which
  #calls the unchanged lnf_verify drivers and prints the per-suite operation counts
  #the paper quotes (40,000 arbitrary-order, 24,910 interleaved); every operation
  #is oracle-checked by the drivers and any failure raises
  import subprocess
  t0 = time.time()
  r = subprocess.run([_sys.executable, _os.path.join(_HERE, "audit", "count_irred_suites.py")],
                     cwd=_os.path.dirname(_HERE), capture_output=True, text=True)
  _sys.stdout.write(r.stdout)
  if r.returncode:
    _sys.stderr.write(r.stderr)
    raise SystemExit("correctness suites failed")
  print("arbitrary-order deletions + interleaved updates: green (%.1fs)" % (time.time() - t0))

  section("Exhaustive small-n suite (paper Table 1): EVERY labeled digraph, n<=4")
  import exhaustive_small
  for n in (2, 3, 4):
    exhaustive_small.main(n)

  section("Exhaustive CFG-class suite (paper Table 1 + enumeration section)")
  #full loopy family at n=5 (1,014,416 classes, the paper number) only with --big
  #(roughly an hour and a half); the default replays the complete loopy families
  #n<=4 and the complete self-loop-free family at n=5 (32,404 classes)
  import exhaustive_noniso
  #paper quotes the n=4 cross-validation (38,912 entry-connected labeled
  #digraphs); it runs under --big, the default tier covers n=3
  exhaustive_noniso.validate_t1t2(4 if BIG else 3)
  for n in (2, 3, 4):
    exhaustive_noniso.main(n)
  exhaustive_noniso.main(5, loops=BIG)

  section("Negative tests: seeded corruptions each checker must reject")
  import negative_checks
  negative_checks.main()

  section("Closed-form machine checks (paper body identity + insertion/deletion localization)")
  import probe_body_identity
  probe_body_identity.main(big=BIG)

  section("Oracle cross-check: Wei et al. (new_algo_loops) = marking collapse transcription (headers, types, records)")
  import check_wei_collapse
  check_wei_collapse.main(4, 50000)

  section("Repair-pass closed forms (set-only locality, localization both sides, D5/D6, candidate completeness, per-phase R3-R5, candidate-interval, sink theorem, stale witness classes)")
  import probe_repair_pass
  probe_repair_pass.main(big=BIG)

  section("Identification-clause corner (thm:r4): k*-switch census, pointer canonicity, claim-target exactness")
  import probe_kstar
  probe_kstar.main(big=BIG)

  section("Certified recomputation fallback (paper thm:fallback): both variants per-op oracle-checked + state-equal")
  import probe_fallback
  probe_fallback.main(big=BIG)

  section("Cost-analysis families (paper Section 5): record churn + propagate rescan")
  import probe_reentry_family, probe_propagate_family
  probe_reentry_family.main([10, 20, 30] + ([40, 60] if BIG else []))
  probe_propagate_family.main([20, 40, 80] + ([160, 320] if BIG else []))

  section("CFG counting formulas (paper enumeration section): machine checks")
  import graph_enum
  graph_enum.verify_graph_enum(verbose=False)
  print("verify_graph_enum: all checks passed")

  section("Views + canonicity (paper Sections 6, 6.4): five forests per state")
  #paper Observation quotes BOTH tiers: the default (30 seeds x 200 steps)
  #and the full tier (100 x 300, --big) -- each must reproduce digit-for-digit
  if BIG:
    lnf_views.verify_dyn_lnf_views(None, seeds=100, steps=300)
  else:
    lnf_views.verify_dyn_lnf_views(None)

  section("LNF-driven dynamic dominators (paper Section 7)")
  ops = v.verify_dyn_dominators_lnf(None)
  print("dominator verification: %d insertions + %d deletions oracle-checked, green" % (ops[0], ops[1]))

  section("Multi-source regression corpus (paper Section 2.3)")
  import model_boundary
  model_boundary.main()

  if BIG:
    section("Wide multi-source fuzz battery (paper Table 1: 32/32 at n=20)")
    fails = 0
    for kind in ("irr", "red"):
      for conn in ("0", "1"):
        r = subprocess.run([_sys.executable, _os.path.join(_os.path.dirname(_HERE),
                            "lnf", "audit", "verify_driver.py"), "lnf_all", kind, conn,
                            "20", "100", ",".join(str(s) for s in range(8))],
                           capture_output=True, text=True)
        ok = r.stdout.count("PASS")
        fails += 8 - ok
        print("battery kind=%s conn=%s: %d/8 PASS" % (kind, conn, ok), flush=True)
    if fails: raise SystemExit("wide battery: %d suite(s) failed" % fails)
    print("wide battery: 32/32 suites PASS")

  section("Candidate-scan ablation (paper Section 5): same implementation, hints off/on")
  lnf_bench.bench_leaf_removal([400, 1600, 6400] + ([25600] if BIG else []))

  section("Dense random churn (paper Section 8, performance boundaries): n=400, m=3n, three seeds")
  #about a minute; timings are machine-dependent (bench_dense_churn.log is the quoted run)
  lnf_bench.bench_random([400])

  section("Adversarial quadratic family (paper Section 8)")
  lnf_bench.bench_ramalingam([100, 200, 400] + ([800] if BIG else []))

  section("Refined-Havlak paper examples incl. the DFS-dependent trigger (paper Section 6.3)")
  import lnf_tests
  lnf_tests.test_refined_havlak_loops()
  print("refined-Havlak split examples reproduced; second orientation triggers no split, as documented")

  cfg_dir = _os.environ.get("CFG_DIR", _os.path.join(_os.path.dirname(_HERE), "cfgs"))
  import bench_irr_realcfg
  missing, total = (bench_irr_realcfg.frozen_sample_status(cfg_dir)
                    if _os.path.isdir(cfg_dir) else (0, -1))
  if total == -1:
    section("Real CFGs: corpus directory not found (%s) -- skipped; set CFG_DIR" % cfg_dir)
  elif missing:
    section("Real CFGs: frozen sample incomplete -- skipped cleanly")
    print("%d of %d files of lnf/audit/samples/irred_realcfg_sample.tsv are not"
          % (missing, total))
    print("under %s (the artifact bundles only the open-source smbd/vsftpd" % cfg_dir)
    print("subset). To reproduce the paper's Section 8 numbers, point CFG_DIR at")
    print("a checkout of https://github.com/GregoryMorse/dyngraph (full corpus)")
    print("and rerun:  CFG_DIR=<checkout>/cfgs python lnf/audit/bench_irr_realcfg.py")
  else:
    section("Real CFGs (paper Section 8): frozen-sample replay + back-edge toggles")
    bench_irr_realcfg.main()

  print("\nAll irreducible-artifact reproductions completed.")

if __name__ == "__main__":
  main()
