"""Table generator for the dynamic-dominators manuscript: reads the
machine-readable benchmark sweep (dom/data/dom_bench_results.csv, produced
by `python dom/lnf_bench_dommethods.py --bench-csv`, >= 3 seeds per
configuration, both selfdomg modes as explicit drivers) and emits
per-(family, n, driver) aggregates -- median with min-max dispersion over
seeds -- as a summary listing (dom_paper/dom_bench_tables.tex) PLUS the
tabular bodies of the paper's Table tab:red640 and Table tab:general as
standalone files (dom_paper/dom_tab_red640_body.tex and
dom_paper/dom_tab_general_body.tex) that the manuscript \\input{}s directly
from its own build directory (referee round 4: no hand-copied table cells
can diverge from the raw data, because there are none).  All generated
tex/csv live in dom_paper/; the artifact builder packages only the raw
CSV and this generator -- the TeX fragments are paper-only and private."""
import csv, os, sys
_ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CSV_PATH = os.path.join(_ROOT, "dom", "data", "dom_bench_results.csv")
TEX_PATH = os.path.join(_ROOT, "dom_paper", "dom_bench_tables.tex")
BODY_RED = os.path.join(_ROOT, "dom_paper", "dom_tab_red640_body.tex")
BODY_GEN = os.path.join(_ROOT, "dom_paper", "dom_tab_general_body.tex")

def _median(xs):
  xs = sorted(xs)
  k = len(xs)
  return xs[k // 2] if k % 2 else 0.5 * (xs[k // 2 - 1] + xs[k // 2])

def load(path=CSV_PATH):
  rows = list(csv.DictReader(open(path)))
  agg = {}
  for r in rows:
    key = (r["family"], int(r["n"]), r["driver"])
    agg.setdefault(key, []).append(r)
  return agg

def main():
  agg = load()
  fams = sorted({k[0] for k in agg})
  ns = sorted({k[1] for k in agg})
  drivers = []
  for k in agg:
    if k[2] not in drivers: drivers.append(k[2])
  lines = []
  for fam in fams:
    for n in ns:
      keys = [(fam, n, d) for d in drivers if (fam, n, d) in agg]
      if not keys: continue
      print(f"-- {fam} n={n}")
      lines.append(f"% {fam} n={n}: median [min--max] over seeds; rem/sgl and us/del")
      for key in keys:
        rs = agg[key]
        ratio = [float(r["rem_over_sgl"]) for r in rs]
        usdel = [float(r["us_per_del"]) for r in rs]
        rmed, rlo, rhi = _median(ratio), min(ratio), max(ratio)
        umed = _median(usdel)
        print(f"  {key[2]:>8}: rem/sgl median {rmed:.3f} [{rlo:.3f}-{rhi:.3f}] "
              f"us/del median {umed:.1f} ({len(rs)} seeds)")
        lines.append(f"{key[2]} & {rmed:.2f} [{rlo:.2f}--{rhi:.2f}] & {umed:.0f} \\\\"
                     f" % {fam} n={n}")
  lines += _tab_red640(agg)
  lines += _tab_general(agg)
  with open(TEX_PATH, "w", newline="\n") as f:
    f.write("\n".join(lines) + "\n")
  print(f"wrote {TEX_PATH}")
  #standalone \input{}-able bodies (rows only, no comments): the manuscript
  #reads these files verbatim, so the printed tables ARE the raw data.
  #The LAST row's trailing \\ is stripped and supplied by the manuscript
  #after \input{} -- LaTeX's end-of-file bookkeeping tokens otherwise open a
  #spurious alignment row and break the following \bottomrule.
  for path, block in ((BODY_RED, _tab_red640(agg)), (BODY_GEN, _tab_general(agg))):
    rows = [l for l in block if l and not l.startswith("%")]
    if rows and rows[-1].rstrip().endswith("\\\\"):
      rows[-1] = rows[-1].rstrip()[:-2].rstrip()
    body = "\n".join(rows) + "\n"
    with open(path, "w", newline="\n") as f:
      f.write(body)
    print(f"wrote {path}")

def _stats(agg, fam, n, drv):
  rs = agg.get((fam, n, drv))
  if not rs: return None
  ratio = [float(r["rem_over_sgl"]) for r in rs]
  usdel = [float(r["us_per_del"]) for r in rs]
  return (_median(usdel), _median(ratio), min(ratio), max(ratio))

def _tab_red640(agg, n=640):
  #paper Table tab:red640: reducible mixed + teardown at n=640, per-driver
  #us/del median and rem/sgl median [min-max] over seeds
  out = ["", "% ==== tab:red640 tabular body (generated; paste verbatim) ===="]
  order = ("selfdoml", "selfdomg", "lnf", "sgl", "sglorig", "treesgl",
           "tarjan", "dbs", "dsnca", "esadecr")
  label = {"lnf": r"\textsf{lnf} (incl.\ DFS)"}
  for drv in order:
    mx = _stats(agg, "red-mixed", n, drv)
    td = _stats(agg, "red-teardown", n, drv)
    if mx is None and td is None: continue
    def cell(s):
      if s is None: return "-- & --"
      return f"{s[0]:.0f} & {s[1]:.3f} [{s[2]:.3f}--{s[3]:.3f}]"
    name = label.get(drv, r"\textsf{%s}" % drv)
    out.append(f"{name} & {cell(mx)} & {cell(td)} \\\\")
  return out

def _tab_general(agg):
  #paper Table tab:general: general families, selfdomg-v/-u, the exact
  #selfdomgx, sglorig and tarjan, rem/sgl medians over seeds per size
  out = ["", "% ==== tab:general tabular body (generated; paste verbatim) ===="]
  fams = ("general-mixed", "general-teardown", "cfglike-mixed")
  drvs = ("selfdomg-v", "selfdomg-u", "selfdomgx", "sglorig", "tarjan")
  ns = sorted({k[1] for k in agg if k[0] in fams})
  for n in ns:
    cells = []
    for fam in fams:
      for drv in drvs:
        s = _stats(agg, fam, n, drv)
        cells.append("--" if s is None else f"{s[1]:.2f}")
    out.append(f"{n}  & " + " & ".join(cells) + r" \\")
  out.append("% dispersion (min--max over seeds) for every cell is in the "
             "listing above and in the CSV")
  return out

if __name__ == "__main__":
  main()
