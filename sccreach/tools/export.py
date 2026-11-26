"""Export formal/ as a standalone repository root (R49).

Usage (from anywhere):
  python -I sccreach/tools/export.py            # (re)create sccreach/export/ and write export/MANIFEST.sha256
  python -I sccreach/tools/export.py --tgz      # also write export.tgz next to it, with export.tgz.sha256

The export holds: the Lean project (formal/ without build output, the Palomar reference copy and the generator that needs the
development ledgers), the errata (JSON, TeX, PDF), the audit notes, the Apache-2.0 LICENSE, the CI scripts and workflows (ci/), and a .gitignore. Palomar checks every
.lean file of the submitted repository, so the export contains only the module files of the project.
"""
import argparse
import hashlib
import shutil
import sys
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
OUT = ROOT / "export"
SKIP_DIRS = {".lake", "__pycache__", "palomar_reference"}
SKIP_FILES = {"tools/gen_yaml.py"}
EXTRA = [("errata/errata.json", "errata/errata.json"), ("errata/ERRATA.md", "errata/ERRATA.md"),
         ("errata/sccreach_errata.tex", "errata/sccreach_errata.tex"),
         ("errata/sccreach_errata.pdf", "errata/sccreach_errata.pdf"),
         ("errata/corrected_algorithms.tex", "errata/corrected_algorithms.tex")]
AUDIT = ["COVERAGE.md", "FIDELITY_AUDIT.md", "IMPLEMENTATION_DIVERGENCE.md", "COST_EVIDENCE.md", "EMPIRICAL_AUDIT.md",
         "CITATION_AUDIT.md", "FIGURES_AUDIT.md"]
GITIGNORE = ".lake/\n__pycache__/\n*.pyc\n"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tgz", action="store_true")
    a = ap.parse_args()
    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir()
    for p in sorted(FORMAL.rglob("*")):
        rel = p.relative_to(FORMAL)
        if not p.is_file() or set(rel.parts) & SKIP_DIRS or rel.as_posix() in SKIP_FILES:
            continue
        d = OUT / rel
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, d)
    for src, dst in EXTRA:
        d = OUT / dst
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / src, d)
    for f in AUDIT:
        d = OUT / "audit" / f
        d.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / "audit" / f, d)
    shutil.copyfile(ROOT / "ci" / "LICENSE", OUT / "LICENSE")
    for sub, dst in (("scripts", "scripts"), ("workflows", ".github/workflows")):
        for f in sorted((ROOT / "ci" / sub).iterdir()):
            d = OUT / dst / f.name
            d.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(f, d)
    (OUT / ".gitignore").write_text(GITIGNORE, encoding="utf-8", newline="\n")
    files = sorted(p for p in OUT.rglob("*") if p.is_file() and p.name != "MANIFEST.sha256")
    lines = ["%s  %s" % (sha(p), p.relative_to(OUT).as_posix()) for p in files]
    (OUT / "MANIFEST.sha256").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    tree = hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()
    n_lean = sum(1 for p in files if p.suffix == ".lean")
    print("exported %d files (%d .lean) to %s; manifest hash %s" % (len(files), n_lean, OUT, tree))
    if a.tgz:
        tgz = ROOT / "export.tgz"
        with tarfile.open(tgz, "w:gz") as t:
            for p in sorted(OUT.rglob("*")):
                if p.is_file():
                    ti = t.gettarinfo(str(p), arcname="sccreach-lean/" + p.relative_to(OUT).as_posix())
                    ti.uid = ti.gid = 0
                    ti.uname = ti.gname = ""
                    ti.mtime = 0
                    ti.mode = 0o644
                    with open(p, "rb") as fh:
                        t.addfile(ti, fh)
        (ROOT / "export.tgz.sha256").write_text("%s  export.tgz\n" % sha(tgz), encoding="utf-8", newline="\n")
        print("wrote", tgz, sha(tgz))
    return 0


if __name__ == "__main__":
    sys.exit(main())
