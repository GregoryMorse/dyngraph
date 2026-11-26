"""Check Section 5 comparative wording against the paper's embedded tables."""
import re
import sys

text = open(sys.argv[1], encoding="utf-8").read()
pattern = re.compile(r"\\begin\{filecontents\*\}\{(\w+\.csv)\}\n(.*?)\\end\{filecontents\*\}", re.S)
for name, body in pattern.findall(text):
    rows = [list(map(float, line.split())) for line in body.strip().splitlines()[1:]]
    inc_lt_ol = [int(r[0]) for r in rows if r[1] < r[3]]
    dec_lt_inc = [int(r[0]) for r in rows if r[2] < r[1]]
    not_below_col = [int(r[0]) for r in rows if not (r[1] < r[4] and r[2] < r[4])]
    print(f"{name}: rows={len(rows)}")
    print(f"  Inc<OL (incremental faster than one offline run): {len(inc_lt_ol)} rows, n={inc_lt_ol[:15]}")
    print(f"  Dec<Inc (decremental faster than incremental): {len(dec_lt_inc)} rows, n={dec_lt_inc[:15]}")
    print(f"  not both below cumulative offline: {len(not_below_col)} rows, n={not_below_col[:15]}")
