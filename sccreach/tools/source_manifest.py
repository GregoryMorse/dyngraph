"""Write or verify sccreach/source/SOURCES.json (immutable source snapshot).

Usage:
  python -I sccreach/tools/source_manifest.py --write    # planning session only
  python -I sccreach/tools/source_manifest.py --verify   # every round gate
  python -I sccreach/tools/source_manifest.py --verify-public  # code-only checkout
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "source"
MANIFEST = SOURCE / "SOURCES.json"

ENTRIES = {
    "published/88_106.pdf": {
        "role": "AUTHORITATIVE published version (target of formalization and errata)",
        "origin": "https://publikacio.uni-eszterhazy.hu/9297/1/88_106.pdf",
        "citation": "G. Morse, T. Kozsik, Fully dynamic strong connectivity and reachability in "
                    "digraphs, Annales Mathematicae et Informaticae 63 (2026) 88-106, "
                    "doi:10.33039/ami.2026.06.002",
        "retrieved_utc": "2026-10-12",
    },
    "published/88_106.layout.txt": {
        "role": "DERIVED text of the published PDF for grep/page anchoring (not authoritative)",
        "origin": "pdftotext 4.00 -enc UTF-8 -layout published/88_106.pdf",
        "retrieved_utc": "2026-10-12",
    },
    "journal_tex/icaiincreachsccfullpaperfinal.tex": {
        "role": "Journal (amiart) LaTeX source; matches the published text; use for exact wording",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/icaiincreachsccfullpaperfinal.tex",
        "retrieved_utc": "2026-10-12",
    },
    "journal_tex/references.bib": {
        "role": "Bibliography of the journal source",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/references.bib",
        "retrieved_utc": "2026-10-12",
    },
    "journal_tex/sccreach.dot": {
        "role": "Graphviz source of published Figure 2 (Appendix A)",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/sccreach.dot",
        "retrieved_utc": "2026-10-12",
    },
    "journal_tex/sccreachinc.dot": {
        "role": "Graphviz source of published Figure 3 (Appendix A)",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/sccreachinc.dot",
        "retrieved_utc": "2026-10-12",
    },
    "journal_tex/sccreachdec.dot": {
        "role": "Graphviz source of published Figure 4 (Appendix A)",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/sccreachdec.dot",
        "retrieved_utc": "2026-10-12",
    },
    "reference/icaiincreachsccfullpaper.tex": {
        "role": "REFERENCE-ONLY pre-journal version supplied by the user (not the target)",
        "origin": "D:/OneDrive/Documents/Projects/ELTE/increachscc/icaiincreachsccfullpaper.tex",
        "retrieved_utc": "2026-10-12",
    },
    "implementation/sccreach.py": {
        "role": "Released implementation cited by the paper [dyngraphrepo]; read-only evidence. BYTE-IDENTICAL to the ICAI2026 release tag (commit 1f1ddfb2631e6b246bb2cfdbf0685dd0b90be4b6)",
        "origin": "git show f5efb494f0408fa0b8b49412c40ff79c334228f3:sccreach.py "
                  "(blob c3271dfecaf105985948900ff2762f6d7723511f; same bytes as git show ICAI2026:sccreach.py)",
        "retrieved_utc": "2026-10-12",
    },
    "implementation/graph.py": {
        "role": "Post-release helper module (NOT the baseline: differs from the ICAI2026 tag in PartitionRefinement, enumeration checks and CFG code; DisjointSet is identical). The baseline is implementation/graph_ICAI2026.py",
        "origin": "git show f5efb494f0408fa0b8b49412c40ff79c334228f3:graph.py "
                  "(blob 38d4920d7cdd2cc2c0002335203f7fc6e876a053)",
        "retrieved_utc": "2026-10-12",
    },
    "implementation/graph_ICAI2026.py": {
        "role": "BASELINE helper module of the ICAI2026 release tag; implementation errata are judged against this and sccreach.py",
        "origin": "git show ICAI2026:graph.py (commit 1f1ddfb2631e6b246bb2cfdbf0685dd0b90be4b6)",
        "retrieved_utc": "2026-10-13",
    },
    "implementation/test_ICAI2026.py": {
        "role": "BASELINE benchmark harness of the ICAI2026 release tag (the later test.py differs)",
        "origin": "git show ICAI2026:test.py (commit 1f1ddfb2631e6b246bb2cfdbf0685dd0b90be4b6)",
        "retrieved_utc": "2026-10-13",
    },
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build():
    files = []
    for rel, meta in sorted(ENTRIES.items()):
        path = SOURCE / rel
        files.append({"path": rel, "sha256": digest(path), "bytes": path.stat().st_size, **meta})
    return {
        "schema_version": 1,
        "policy": "Immutable. Never edit, re-download or re-extract these files in a round. "
                  "A changed hash is a blocking error; record it and stop.",
        "files": files,
    }


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--verify-public", action="store_true",
                      help="verify the immutable implementation without requiring manuscript files")
    args = parser.parse_args()
    if args.write:
        MANIFEST.write_text(json.dumps(build(), indent=2) + "\n", encoding="utf-8")
        print(f"wrote {MANIFEST}")
        return 0
    recorded = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if {entry["path"] for entry in recorded["files"]} != set(ENTRIES):
        print("SOURCE MANIFEST MISMATCH: missing or unexpected records")
        return 1
    bad = []
    checked = 0
    for entry in recorded["files"]:
        path = SOURCE / entry["path"]
        if args.verify_public and not entry["path"].startswith("implementation/") and not path.exists():
            continue
        checked += 1
        if not path.is_file() or path.stat().st_size != entry["bytes"] or digest(path) != entry["sha256"]:
            bad.append(entry["path"])
    extra = {p.relative_to(SOURCE).as_posix() for p in SOURCE.rglob("*") if p.is_file()}
    extra -= {e["path"] for e in recorded["files"]} | {"SOURCES.json"}
    if bad or extra:
        print(f"SOURCE MANIFEST MISMATCH changed={bad} unexpected={sorted(extra)}")
        return 1
    scope = "public code-only" if args.verify_public else "full snapshot"
    print(f"source manifest OK ({scope}; {checked} files)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
