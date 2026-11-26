"""Source-hygiene check for dom/formal: module header, line cap, forbidden tokens, claims.json shape."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "formal"
CAP = 10000
FORBIDDEN = [r"\bsorry\b", r"\baxiom\b", r"native_decide", r"\bunsafe\b", r"\bimport\s+LNF\b"]

def code_only(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)

def main():
    bad = []
    files = [p for p in LEAN.rglob("*.lean") if ".lake" not in p.parts]
    for p in sorted(files):
        text = p.read_text(encoding="utf-8")
        lines = text.count("\n") + 1
        rel = p.relative_to(ROOT)
        if lines > CAP:
            bad.append(f"{rel}: {lines} lines > {CAP}")
        if p.name not in ("lakefile.lean",) and not text.startswith("module"):
            bad.append(f"{rel}: missing `module` header")
        body = code_only(text)
        for pat in FORBIDDEN:
            if re.search(pat, body):
                bad.append(f"{rel}: forbidden token {pat}")
    claims = json.loads((ROOT / "claims.json").read_text(encoding="utf-8"))
    if not claims:
        bad.append("claims.json empty")
    for b in bad:
        print("FAIL", b)
    print(f"{len(files)} Lean files checked, {len(bad)} problems")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
