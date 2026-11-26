"""Generate enum_paper/appendix_terms.tex (OEIS-window prefixes plus
the R_s and N_j triangles) and rfg_enum/sequence_data.json (every
family's complete computed terms, machine-readable, tracked in the
repository).  Run from the repo root:

    python rfg_enum/gen_appendix_terms.py
    python rfg_enum/gen_appendix_terms.py --metadata-only

The paper appendix caps each family at roughly the 260-character OEIS
DATA window and omits the unrestricted CFG baseline families; the full
depth of every family (baselines included) goes to sequence_data.json
and to the b-files (rfg_enum.core.write_oeis_bfiles).  When the
manuscript directory enum_paper/ is absent (e.g. a code-only checkout)
only sequence_data.json is written.

``--metadata-only`` rebuilds the appendix and refreshes catalogue metadata
from the already verified terms in ``sequence_data.json``.  It is intended
for newly assigned OEIS identifiers and avoids recomputing the expensive
moment tables when no numerical term changed.
"""
import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from rfg_enum.core import (OEIS_PROPOSALS, count_labeled_strong_s_valid,
                           _tt_distribution)

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER_DIR = os.path.join(os.path.dirname(HERE), "enum_paper")
OUT = os.path.join(PAPER_DIR, "appendix_terms.tex")
OUT_JSON = os.path.join(HERE, "sequence_data.json")

RS_MAX = 10  # R_s triangle depth (disk tables + _RS_BIG constants)
NJ_MAX = 10  # N_j distribution depth
DATA_WINDOW = 260  # OEIS DATA line budget, in characters

# Unrestricted CFG baselines: computed for OEIS/library purposes but
# peripheral to reducible flow-graph theory -- supplement only.
BASELINE_KEYS = {
    "labeled_cfgs", "labeled_cfgs_single_sink", "unlabeled_cfgs_loops",
    "unlabeled_cfgs_single_sink", "unlabeled_cfgs_single_sink_loops",
    "unlabeled_single_source_sink_loops",
}


def texnum(v):
  """Exact digit string, with \\allowbreak every 24 digits so terms
  longer than a line can wrap (LaTeX cannot hyphenate digit runs)."""
  s = str(v)
  if len(s) <= 24:
    return s
  return "\\allowbreak ".join(s[i:i + 24] for i in range(0, len(s), 24))


def data_window(terms):
  """OEIS-style DATA prefix: as many terms as fit in DATA_WINDOW chars
  (comma+space separated), at least four."""
  out, used = [], 0
  for t in terms:
    s = str(t)
    add = len(s) + (2 if out else 0)
    if out and len(out) >= 4 and used + add > DATA_WINDOW:
      break
    out.append(s)
    used += add
  return out, len(out) < len(terms)


def family_block(p, terms):
  window, truncated = data_window(terms)
  key = p["key"].replace("_", "\\_")
  status = " (experimental)" if p.get("experimental") else ""
  oeis = f" (OEIS {p['oeis_id']})" if p.get("oeis_id") else ""
  body = ",\n".join(texnum(int(t)) for t in window)
  tail = (f"\n(terms {p['offset']}..{p['offset'] + len(window) - 1} of "
          f"{len(terms)} computed; the complete table is in the "
          "repository's \\texttt{rfg\\_enum/sequence\\_data.json} "
          "and b-files)."
          if truncated else "")
  return (f"\\paragraph{{\\texttt{{{key}}}{status}{oeis}, offset "
          f"{p['offset']}.}}\n{p['name']}\n\\begin{{quote}}\\raggedright\n"
          f"{body}.{tail}\n\\end{{quote}}\n")


def rs_triangle(cached=None):
  lines = [
      "\\paragraph{The fixed-subset triangle $R_s(m)$.} Rows $m$, entries",
      "$s=1,\\dots,m$ ($R_1(m)$ is the strong reducible count $W(m)$;",
      "$R_m(m)=\\Vall(m)$).",
      "\\begin{quote}\\raggedright"]
  for m in range(1, RS_MAX + 1):
    values = (cached[str(m)] if cached is not None else
              [count_labeled_strong_s_valid(m, s)
               for s in range(1, m + 1)])
    row = [texnum(v) for v in values]
    lines.append(f"$m={m}$:\\ " + ",\n".join(row) + ".\\\\")
  lines.append("\\end{quote}")
  return "\n".join(lines) + "\n"


def nj_table(cached=None):
  lines = [
      "\\paragraph{The valid-header distributions $N_j(m)$.} Rows $m\\ge 2$,",
      "entries $j=0,\\dots,m$ (the number of labeled strong digraphs on",
      "$m$ vertices with exactly $j$ valid headers; $N_1\\equiv 0$ for",
      "$m\\ge 2$ by the sink-hop theorem, while $m=1$ is the trivial",
      "$N_1(1)=1$).",
      "\\begin{quote}\\raggedright"]
  for m in range(2, NJ_MAX + 1):
    dist = cached[str(m)] if cached is not None else _tt_distribution(m)
    row = [texnum(v) for v in dist]
    lines.append(f"$m={m}$:\\ " + ",\n".join(row) + ".\\\\")
  lines.append("\\end{quote}")
  return "\n".join(lines) + "\n"


def _cached_catalogue():
  """Load and validate the existing numerical catalogue."""
  with open(OUT_JSON, encoding="utf-8") as fh:
    data = json.load(fh)
  families = data.get("families", {})
  expected = {p["key"] for p in OEIS_PROPOSALS}
  if set(families) != expected:
    raise ValueError("cached sequence catalogue keys do not match core.py")
  all_terms = {}
  for p in OEIS_PROPOSALS:
    record = families[p["key"]]
    if record.get("offset") != p["offset"]:
      raise ValueError("cached offset mismatch for %s" % p["key"])
    terms = record.get("terms", ())
    if len(terms) < p["bterms"]:
      raise ValueError("cached term depth is too short for %s" % p["key"])
    all_terms[p["key"]] = [int(v) for v in terms[:p["bterms"]]]
  return data, all_terms


def main(metadata_only=False):
  cached = None
  if metadata_only:
    cached, all_terms = _cached_catalogue()
  else:
    all_terms = {}
    for p in OEIS_PROPOSALS:
      all_terms[p["key"]] = [int(p["fn"](n)) for n in
                             range(p["offset"],
                                   p["offset"] + p["bterms"])]
  blocks = [
      "% AUTO-GENERATED by gen_appendix_terms.py -- do not edit by hand.",
      "\\section{Sequence prefixes and the moment triangles}"
      "\\label{app:terms}",
      "",
      "Each new sequence of the paper, to roughly the 260-character OEIS",
      "DATA window (offset and catalogue key; assigned OEIS identifiers",
      "are printed with their families); the complete",
      "computed tables -- often far deeper -- ship in the repository as",
      "\\texttt{rfg\\_enum/sequence\\_data.json} and as OEIS b-files",
      "(pre-generated in the \\texttt{artifacts/} bundles), and the",
      "unrestricted CFG baseline families appear only there.  The",
      "$R_s(m)$ and $N_j(m)$ triangles are printed in full through",
      "$m=10$: they are the central objects of the moment method and the",
      "cross-checks of Section~\\ref{sec:ledger} act on them.",
      ""]
  for p in OEIS_PROPOSALS:
    if p["key"] in BASELINE_KEYS:
      continue
    blocks.append(family_block(p, all_terms[p["key"]]))
  blocks.append(rs_triangle(cached.get("rs_triangle") if cached else None))
  blocks.append(nj_table(cached.get("nj_distribution") if cached else None))
  text = "\n".join(blocks)
  wrote_tex = os.path.isdir(PAPER_DIR)
  if wrote_tex:
    with open(OUT, "w", newline="\n") as fh:
      fh.write(text)
  else:
    print(f"note: {PAPER_DIR} absent -- skipping appendix_terms.tex")
  data = {
      "comment": "Complete computed terms of every family (offset given); "
                 "generated by rfg_enum/gen_appendix_terms.py; see "
                 "rfg_enum/README.md.",
      "rs_triangle": (cached["rs_triangle"] if cached else
                      {str(m): [int(count_labeled_strong_s_valid(m, s))
                                for s in range(1, m + 1)]
                       for m in range(1, RS_MAX + 1)}),
      "nj_distribution": (cached["nj_distribution"] if cached else
                           {str(m): [int(v) for v in _tt_distribution(m)]
                            for m in range(2, NJ_MAX + 1)}),
      "families": {p["key"]: {
                                "offset": p["offset"],
                                "terms": all_terms[p["key"]],
                                **({"oeis_id": p["oeis_id"]}
                                   if p.get("oeis_id") else {}),
                                **({"oeis_status": p["oeis_status"]}
                                   if p.get("oeis_status") else {}),
                                **({"joeis_status": p["joeis_status"]}
                                   if p.get("joeis_status") else {}),
                                **({"joeis_url": p["joeis_url"]}
                                   if p.get("joeis_url") else {}),
                                **({"program_family": p["program_family"]}
                                   if p.get("program_family") else {}),
                                **({"program_anchor": p["program_anchor"]}
                                   if p.get("program_anchor") else {}),
                                **({"program_file": p["prog_file"]}
                                   if p.get("prog_file") else {}),
                              }
                   for p in OEIS_PROPOSALS},
  }
  with open(OUT_JSON, "w", newline="\n") as fh:
    json.dump(data, fh, indent=1)
  if wrote_tex:
    print(f"wrote {OUT}: {len(text)} chars, "
          f"{len(OEIS_PROPOSALS) - len(BASELINE_KEYS)} families in paper")
  print(f"wrote {OUT_JSON}: {len(OEIS_PROPOSALS)} families full depth")


if __name__ == "__main__":
  parser = argparse.ArgumentParser(description=__doc__)
  parser.add_argument(
      "--metadata-only", action="store_true",
      help="reuse verified terms in sequence_data.json")
  main(metadata_only=parser.parse_args().metadata_only)
