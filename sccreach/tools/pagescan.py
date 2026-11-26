"""Check each claim's page against the published PDF text (best effort, prose fragments).

Prints claims whose prose fragments are not found on the stated page, and where they are found.
"""
import json, re, sys
sys.path.insert(0, "tools")
import quotes

FIRST = 88
txt = open("source/published/88_106.layout.txt", encoding="utf-8").read()
pages = txt.split("\f")


def pnorm(s):
    s = re.sub(r"-\n\s*", "", s)           # hyphenation
    s = s.replace("ﬁ", "fi").replace("ﬂ", "fl").replace("ﬀ", "ff")
    s = re.sub(r"[^A-Za-z0-9]+", "", s)
    return s.lower()


P = [pnorm(p) for p in pages]
claims = json.load(open("claims.json", encoding="utf-8"))["claims"]
bad = skipped = ok = 0
for c in claims:
    for frag in quotes.parts(c["quote"]):
        n = quotes.norm(frag)
        if len(n) < 25:
            continue
        hits = [FIRST + i for i, p in enumerate(P) if n in p]
        if c["page"] is None:
            continue
        if not hits:
            skipped += 1
            if "-v" in sys.argv:
                print("math/unmatched", c["id"], frag[:70])
        elif c["page"] not in hits:
            bad += 1
            print("PAGE", c["id"], "stated", c["page"], "found", hits, "|", frag[:70])
        else:
            ok += 1
print("ok", ok, "wrong", bad, "unmatched", skipped)
