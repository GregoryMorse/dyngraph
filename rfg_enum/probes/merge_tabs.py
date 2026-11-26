"""Merge deg_sweep worker dumps (and the legacy deg7_tables.json seed) into
the rfg_enum persistent caches: s_core_degree_tables.json,
ffd_asm_tables.json, ff_asm_tables.json."""
import os, json, glob, ast

REPO = r"d:\Source\Repos\dyngraph"
PKG = os.path.join(REPO, "rfg_enum")
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "degtabs")


def load(path):
    if os.path.exists(path):
        with open(path) as fh:
            return json.load(fh)
    return {}


def save(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(obj, fh)
    os.replace(tmp, path)


# -- degree tables ----------------------------------------------------------
degpath = os.path.join(PKG, "s_core_degree_tables.json")
deg = load(degpath)

seed = os.path.join(HERE, "deg7_tables.json")
if os.path.exists(seed):
    for s, tab in load(seed).items():
        key = "7,%s" % s
        if key not in deg:
            # legacy inner keys are bare comma lists; normalise to repr tuples
            deg[key] = {repr(tuple(int(x) for x in k.split(",") if x)): v
                        for k, v in tab.items()}

for f in glob.glob(os.path.join(OUT, "deg_*_*.json")):
    base = os.path.basename(f)[4:-5]
    c, s = base.split("_")
    key = "%s,%s" % (c, s)
    if key not in deg:
        deg[key] = load(f)
save(degpath, deg)
print("degree tables:", len(deg), "entries ->", degpath)

# -- refined assembly tables ------------------------------------------------
dasmpath = os.path.join(PKG, "ffd_asm_tables.json")
dasm = load(dasmpath)
for f in glob.glob(os.path.join(OUT, "dasm_*_*.json")):
    for k, tab in load(f).items():
        if k not in dasm:
            dasm[k] = tab
save(dasmpath, dasm)
print("refined asm tables:", len(dasm), "entries ->", dasmpath)

# -- plain assembly tables --------------------------------------------------
asmpath = os.path.join(PKG, "ff_asm_tables.json")
asm = load(asmpath)
new = 0
for f in glob.glob(os.path.join(OUT, "asm_*_*.json")):
    for k, tab in load(f).items():
        if k not in asm:
            asm[k] = tab
            new += 1
save(asmpath, asm)
print("plain asm tables:", len(asm), "entries (%d new) ->" % new, asmpath)
print("MERGE-DONE")
