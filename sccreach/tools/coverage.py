"""Sentence coverage: which sentences of the journal TeX body are not touched by any claim quote.

Usage: python -I tools/coverage.py [--all]
A sentence is covered if a claim fragment (>= 20 normalized chars) lies inside it or
the sentence (>= 20 chars) lies inside a fragment, or they share a 20-char window.
"""
import json, re, sys
sys.path.insert(0, "tools")
import quotes

TEX = "source/journal_tex/icaiincreachsccfullpaperfinal.tex"
lines = open(TEX, encoding="utf-8").read().split("\n")

# body: from \section{Introduction} to \end{document}, skipping algorithm/figure/table/bib blocks
start = next(i for i, l in enumerate(lines) if "\\section{Introduction}" in l)
SKIP_BEGIN = re.compile(r"\\begin\{(algorithm|figure|table|tikzpicture|lstlisting|thebibliography|filecontents)")
SKIP_END = re.compile(r"\\end\{(algorithm|figure|table|tikzpicture|lstlisting|thebibliography|filecontents)")
sents = []
skip = 0
section = ""
for i in range(start, len(lines)):
    l = lines[i]
    m = re.match(r"\\(sub)*section\*?\{([^}]*)\}", l)
    if m:
        section = m.group(2)
    if SKIP_BEGIN.search(l):
        skip += 1
    if skip == 0 and l.strip() and not l.lstrip().startswith(("\\", "%")):
        for s in re.split(r"(?<=[.!?])\s+(?=[A-Z\\$])", l):
            if len(quotes.norm(s)) >= 20:
                sents.append((i + 1, section, s.strip()))
    if SKIP_END.search(l):
        skip = max(0, skip - 1)

claims = json.load(open("claims.json", encoding="utf-8"))["claims"]
frags = [quotes.norm(f) for c in claims for f in quotes.parts(c["quote"]) if len(quotes.norm(f)) >= 20]


def covered(sn):
    for f in frags:
        if f in sn or sn in f:
            return True
        w = f[:20]
        if w in sn:
            return True
    return False


unc = [(ln, sec, s) for ln, sec, s in sents if not covered(quotes.norm(s))]
print(f"sentences {len(sents)} uncovered {len(unc)}")
for ln, sec, s in unc:
    print(f"L{ln} [{sec}] {s[:230]}")
