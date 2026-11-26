"""Figures 2-4 provenance (round R06).

  python -I sccreach/ref/figures_audit.py --impl sccreach/source/implementation \
      --sources sccreach/source/journal_tex --pdf-text sccreach/source/published/88_106.layout.txt \
      --out sccreach/evidence/R06

Runs the released generator (sccreach.paper_inc_dec_scc, from a temporary copy), parses its three DOT
texts and compares them with the three .dot files of the journal TeX (graph edges, SCC-DAG edges, node
labels) and with the label text of the published PDF.
"""
import argparse
import json
import re
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import differential as D  # noqa: E402


def parse(text):
    graph_edges = sorted({(int(a), int(b)) for a, b in re.findall(r"(?<![A-Za-z0-9])(\d+)->(\d+)", text)})
    dag_edges = sorted({(int(a), int(b)) for a, b in re.findall(r"r(\d+)->r(\d+)", text)})
    labels = sorted(set(re.findall(r'r\d+ \[label="([^"]*)"\]', text)))
    return {"graph_edges": graph_edges, "dag_edges": dag_edges, "labels": labels}


def main():
    ap = argparse.ArgumentParser()
    for k in ("impl", "sources", "pdf_text", "out"):
        ap.add_argument("--" + k.replace("_", "-"), required=True)
    a = ap.parse_args()
    impl, tmp = D.load_impl(a.impl)
    outdir = tempfile.mkdtemp(prefix="figs_")
    impl.paper_inc_dec_scc(outdir)
    gen = (Path(outdir) / "scc_graph_dot.txt").read_text(encoding="utf-8")
    parts = re.split(r"\n\n", gen)
    generated = {"fig2": parse(parts[0]), "fig3": parse(parts[1]), "fig4": parse(parts[2])}
    paper = {"fig2": parse(Path(a.sources, "sccreach.dot").read_text(encoding="utf-8")),
             "fig3": parse(Path(a.sources, "sccreachinc.dot").read_text(encoding="utf-8")),
             "fig4": parse(Path(a.sources, "sccreachdec.dot").read_text(encoding="utf-8"))}
    pdf = Path(a.pdf_text).read_text(encoding="utf-8")
    report = {}
    for f in ("fig2", "fig3", "fig4"):
        g, p = generated[f], paper[f]
        row = {}
        for key in ("graph_edges", "dag_edges", "labels"):
            gs, ps = set(map(tuple, g[key])) if key != "labels" else set(g[key]), set(map(tuple, p[key])) if key != "labels" else set(p[key])
            row[key] = {"only_in_generator": sorted(gs - ps), "only_in_paper_tex": sorted(ps - gs)}
        row["paper_labels_found_in_pdf_text"] = {lab: (lab in pdf) for lab in p["labels"]}
        report[f] = row
    (Path(a.out)).mkdir(parents=True, exist_ok=True)
    (Path(a.out) / "figures_diff.json").write_text(json.dumps(report, indent=1), encoding="utf-8")
    print(json.dumps({f: {k: v for k, v in r.items() if k != "paper_labels_found_in_pdf_text"} for f, r in report.items()}, indent=1))
    print("labels missing from the PDF text:", [(f, l) for f, r in report.items() for l, ok in r["paper_labels_found_in_pdf_text"].items() if not ok])


if __name__ == "__main__":
    main()
