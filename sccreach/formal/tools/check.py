"""Compliance checker for sccreach/formal (run: python -I sccreach/formal/tools/check.py [--axioms LOG])."""
import argparse
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = ["native_decide", "implemented_by", "extern", "unsafe", "debug.skipKernelTC", "axiom ", "admit"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LINE_CAP, CHALLENGE_LINES, CHALLENGE_BYTES = 10000, 1000, 100 * 1024


def strip(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--.*", "", text)


def check_files():
    errs = []
    files = [p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts]
    for p in files:
        rel = p.relative_to(ROOT).as_posix()
        raw = p.read_text(encoding="utf-8")
        lines = raw.split("\n")
        if not lines[0].strip() == "module":
            errs.append(f"{rel}: first line is not 'module'")
        if len(lines) > LINE_CAP:
            errs.append(f"{rel}: {len(lines)} lines > {LINE_CAP}")
        body = strip(raw)
        for tok in FORBIDDEN:
            if re.search(r"(?<![\w.])" + re.escape(tok.strip()) + (r"\b" if tok.endswith(" ") or tok[-1].isalnum() else ""), body) and not (tok == "axiom " and not re.search(r"^\s*axiom\b", body, re.M)):
                errs.append(f"{rel}: forbidden token {tok.strip()!r}")
        if rel != "Challenge.lean" and re.search(r"\b(sorry)\b", body):
            errs.append(f"{rel}: sorry outside Challenge.lean")
        if re.search(r"partial\s+def", body):
            errs.append(f"{rel}: partial def (allowed only if no theorem mentions it; review manually)")
        if rel == "Challenge.lean":
            if len(lines) > CHALLENGE_LINES:
                errs.append(f"Challenge.lean: {len(lines)} lines > {CHALLENGE_LINES}")
            if len(raw.encode()) > CHALLENGE_BYTES:
                errs.append(f"Challenge.lean: {len(raw.encode())} bytes > {CHALLENGE_BYTES}")
    return files, errs


def check_axioms(log):
    errs = []
    text = Path(log).read_text(encoding="utf-8", errors="replace")
    seen = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        seen += 1
        bad = {a.strip() for a in m.group(2).split(",")} - ALLOWED_AXIOMS
        if bad:
            errs.append(f"{m.group(1)}: disallowed axioms {sorted(bad)}")
    if re.search(r"sorryAx", text):
        errs.append("sorryAx in the axiom log")
    return seen + len(re.findall(r"does not depend on any axioms", text)), errs


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--axioms", help="log of `lake build Audit` containing #print axioms output")
    a = ap.parse_args()
    files, errs = check_files()
    print(f"{len(files)} .lean files checked")
    if a.axioms:
        n, e2 = check_axioms(a.axioms)
        print(f"{n} #print axioms entries")
        errs += e2
    for e in errs:
        print("FAIL", e)
    sys.exit(1 if errs else 0)
