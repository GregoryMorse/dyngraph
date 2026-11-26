"""Render errata/errata.json to errata/sccreach_errata.tex (and optionally build the PDF).

Usage (from anywhere):
  python -I sccreach/tools/render_errata.py            # write the .tex
  python -I sccreach/tools/render_errata.py --build    # write, build twice with pdflatex, check the log

The main body lists confirmed-* errata only. Candidates would be listed in an appendix while
SHOW_CANDIDATES is true (off since R48). The appendix holds the corrected algorithms (errata/corrected_algorithms.tex).
"""
import hashlib
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
ERR = ROOT / "errata"
TEX = ERR / "sccreach_errata.tex"
SHOW_CANDIDATES = False  # R48: no candidate errata remain
CONFIRMED = {"confirmed-computational", "confirmed-lean", "confirmed-audit"}
CANDIDATE = {"candidate", "candidate-prechecked"}
SEVERITY_ORDER = {"major": 0, "moderate": 1, "minor": 2}

SPECIAL = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_",
           "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}",
           "<": r"\textless{}", ">": r"\textgreater{}", "|": r"\textbar{}"}


def formal_tree_hash():
    """SHA-256 over the sorted (relative path, file hash) pairs of formal/, build artifacts excluded."""
    root = ROOT / "formal"
    skip = {".lake", "__pycache__"}
    files = sorted(p for p in root.rglob("*") if p.is_file() and not (set(p.relative_to(root).parts) & skip))
    h = hashlib.sha256()
    for p in files:
        h.update(("%s %s\n" % (p.relative_to(root).as_posix(), hashlib.sha256(p.read_bytes()).hexdigest())).encode())
    return h.hexdigest(), len(files)


def esc(s):
    return "".join(SPECIAL.get(ch, ch) for ch in s).replace("/", "/\\allowbreak{}")


def code(s):
    """Escaped text in typewriter font; long runs may break after punctuation."""
    t = esc(s)
    t = re.sub(r"(,|;|\)|/|\\_)", r"\1\\allowbreak{}", t)
    t = t.replace("/\\allowbreak{}\\allowbreak{}", "/\\allowbreak{}")
    return r"\texttt{" + t + "}"


def prose(s):
    """Prose with ASCII mathematics: keep words, put code-like tokens in typewriter font."""
    out = []
    for tok in re.split(r"(\s+)", s):
        if tok.isspace() or not tok:
            out.append(tok)
        elif re.search(r"[\\^_<>=|\[\]{}*]|\bcap\b|\bcup\b|\w\(.*\)", tok):
            m = re.fullmatch(r"(.*?)([.,;:]*)", tok)
            out.append(code(m.group(1)) + esc(m.group(2)))
        else:
            out.append(esc(tok))
    return "".join(out)


def section(e):
    loc = e["location"]
    ev = e["evidence"]
    status = e["status"]
    lines = [r"\subsection{%s: %s}" % (e["id"], prose(e["title"])),
             r"\label{err:%s}" % e["id"],
             r"\begin{description}[leftmargin=0pt,labelindent=0pt,font=\bfseries]",
             r"\item[Location] page %s; %s." % (loc["page"], prose(loc["where"])),
             r"\item[Severity and status] %s; \texttt{%s}." % (e["severity"], esc(status)),
             r"\item[Published text] %s" % code(e["published_text"]),
             r"\item[Problem] %s" % prose(e["problem"]),
             r"\item[Correction] %s" % prose(e["correction"])]
    ev_bits = []
    for k, v in ev.items():
        if k == "rounds":
            ev_bits.append("formalization rounds " + ", ".join(v))
        elif k == "lean":
            ev_bits.append("Lean theorems: " + ", ".join(code(t.replace("SccReach.", "")) for t in v))
        elif isinstance(v, list):
            ev_bits.append("%s: %s" % (k, ", ".join(esc(str(t)) for t in v)))
        else:
            ev_bits.append("%s: %s" % (k, prose(v)))
    lines.append(r"\item[Evidence] %s." % "; ".join(ev_bits))
    if e.get("merged_into"):
        lines.append(r"\item[Merged into] %s." % esc(e["merged_into"]))
    lines.append(r"\end{description}")
    return "\n".join(lines)


def build_tex(data):
    errata = sorted(data["errata"], key=lambda e: (SEVERITY_ORDER[e["severity"]], e["id"]))
    confirmed = [e for e in errata if e["status"] in CONFIRMED]
    cands = [e for e in errata if e["status"] in CANDIDATE]
    other = [e for e in errata if e["status"] not in CONFIRMED | CANDIDATE]
    shown = confirmed + (cands if SHOW_CANDIDATES else []) + other
    L = []
    A = L.append
    A(r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage{lmodern}
\usepackage{amsmath,amssymb}
\usepackage[margin=2.5cm]{geometry}
\usepackage{enumitem}
\usepackage{longtable}
\usepackage{booktabs}
\usepackage{array}
\usepackage{algorithm}
\usepackage{algpseudocode}
\usepackage[hidelinks]{hyperref}
\emergencystretch=3em
\raggedright
\raggedbottom
\title{Errata and corrections for\\ ``Fully dynamic strong connectivity and reachability in digraphs''}
\author{Compiled from the Lean formalization project \texttt{sccreach}}
\date{Generated from \texttt{errata/errata.json}}
\begin{document}
\maketitle""")
    A(r"\noindent\textbf{Paper.} " + esc(data["paper"]) + ".")
    A("")
    A(r"\medskip\noindent\textbf{Status of this document.} Every erratum is confirmed: by a Lean theorem in the "
      r"\texttt{sccreach} project (\texttt{confirmed-lean}), or by a recorded literature, data or implementation "
      r"audit (\texttt{confirmed-audit}); no candidate remains. Appendix~\ref{app:algorithms} gives the corrected "
      r"algorithms as formalized, with the Lean theorems that justify them.")
    A("")
    A(r"\medskip\noindent\textbf{Baseline for implementation errata.} " + prose(data["implementation_baseline"]))
    A("")
    h, n = formal_tree_hash()
    A(r"\medskip\noindent\textbf{Formal tree.} SHA-256 of the \texttt{formal/} tree (%d files, sorted path and file hash; "
      r"build artifacts excluded): \texttt{%s}. Lean \texttt{leanprover/lean4:v4.35.0-rc3}, core only, no \texttt{sorry}, "
      r"axioms \texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}." % (n, h))
    A("")
    A(r"\subsection*{Legend}")
    A(r"\begin{itemize}[nosep]")
    for k, v in data["severity_values"].items():
        A(r"\item \textbf{%s}: %s." % (k, esc(v)))
    for k in ("confirmed-lean", "confirmed-computational", "confirmed-audit", "candidate-prechecked", "candidate"):
        A(r"\item \texttt{%s}: %s." % (k, esc(data["status_values"][k])))
    A(r"\end{itemize}")
    A(r"\section{Summary}")
    A(r"{\small\begin{longtable}{@{}lllrp{6.2cm}@{}}")
    A(r"\toprule ID & Severity & Status & Page & Title \\ \midrule \endhead")
    for e in shown:
        A(r"\hyperref[err:%s]{%s} & %s & \texttt{%s} & %s & %s \\" %
          (e["id"], e["id"], e["severity"], esc(e["status"]), e["location"]["page"], prose(e["title"])))
    A(r"\bottomrule")
    A(r"\end{longtable}}")
    A("")
    A(r"\section{Confirmed errata}")
    if confirmed:
        for e in confirmed:
            A(section(e))
    else:
        A(r"No erratum is confirmed yet. This section is filled as the formalization rounds confirm the "
          r"candidates of Appendix~\ref{app:candidates}.")
    if SHOW_CANDIDATES or other:
        A(r"\appendix")
        A(r"\section{Under investigation (not confirmed)}\label{app:candidates}")
        if SHOW_CANDIDATES:
            A(r"\noindent These items were found by reading the paper and the released implementation. Each is "
              r"scheduled for confirmation in the formalization round named under its evidence; items marked "
              r"\texttt{candidate-prechecked} were reproduced by a scratch script that is not admissible as evidence.")
            for e in cands:
                A(section(e))
        if other:
            A(r"\section{Rejected or merged}")
            for e in other:
                A(section(e))
    else:
        A(r"\appendix")
    A(r"\section{Corrected algorithms}\label{app:algorithms}")
    A((ERR / "corrected_algorithms.tex").read_text(encoding="utf-8"))
    A(r"\end{document}")
    return "\n".join(L) + "\n"


def run_build():
    log = []
    runner = REPO / "lnf" / "formal" / "tools" / "memory_exec.py"
    stats = ROOT / "evidence" / "R02" / "memory.json"
    stats.parent.mkdir(parents=True, exist_ok=True)
    for i in (1, 2):
        cmd = [sys.executable, str(runner), "--stats", str(stats), "--", "pdflatex", "-interaction=nonstopmode",
               "-halt-on-error", "-file-line-error", TEX.name]
        r = subprocess.run(cmd, cwd=ERR, capture_output=True, text=True, encoding="utf-8", errors="replace")
        log.append("=== pass %d: exit %d ===\n%s%s" % (i, r.returncode, r.stdout, r.stderr))
        if r.returncode != 0:
            (ERR / "build.log").write_text("\n".join(log), encoding="utf-8")
            print("LaTeX failed on pass %d; see errata/build.log" % i)
            return 1
    text = TEX.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    problems = []
    if re.search(r"^!|LaTeX Error|Undefined control", text, re.M):
        problems.append("LaTeX errors")
    if re.search(r"Reference .* undefined|There were undefined references|Citation .* undefined", text):
        problems.append("undefined references")
    for m in re.finditer(r"Overfull \\hbox \(([0-9.]+)pt too wide\)", text):
        if float(m.group(1)) > 10:
            problems.append("overfull box %spt" % m.group(1))
    if re.search(r"Rerun to get|may have changed", text):
        problems.append("labels changed after the second pass")
    log.append("=== final log check: %s ===" % (", ".join(problems) or "clean"))
    (ERR / "build.log").write_text("\n".join(log) + "\n--- sccreach_errata.log ---\n" + text, encoding="utf-8")
    pdf = TEX.with_suffix(".pdf")
    if problems or not pdf.exists():
        print("build problems:", ", ".join(problems) or "no PDF")
        return 1
    print("built %s (%d bytes)" % (pdf.relative_to(REPO), pdf.stat().st_size))
    return 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--build", action="store_true")
    a = ap.parse_args()
    data = json.loads((ERR / "errata.json").read_text(encoding="utf-8"))
    TEX.write_text(build_tex(data), encoding="utf-8", newline="\n")
    print("wrote", TEX.relative_to(REPO))
    return run_build() if a.build else 0


if __name__ == "__main__":
    sys.exit(main())
