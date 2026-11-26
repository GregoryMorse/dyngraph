"""Classify frozen auditor findings for the two current private arXiv ZIPs.

The source ZIPs and raw auditor reports are immutable inputs to this receipt.
The earlier auditor script is reused byte-for-byte, not described as a newer
version of the unavailable Downloads packages.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import zipfile


ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "bfs/formal/palomar/arxiv-current-static-207.json"
AUDITOR = "bfs_paper/submission_audit_2026-09-11/auditor_skills/arxiv-submission-auditor/scripts/audit_tex.py"
AUDIT_DIR = "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25"
PAPERS = {
    "ordinary": {
        "source": "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip",
        "report": f"{AUDIT_DIR}/ordinary-citation-static.json",
        "main": "dynamicbfs.tex",
        "citation_keys": 10,
        "citation_occurrences": 10,
        "archive_members": 7,
        "false_path_lines": [392],
        "real_blockers": ["ARTIFACT_GITHUB_IN_PAPER", "ARTIFACT_GITHUB_IN_COMMENTS",
                          "ARTIFACT_GITHUB_METADATA", "ARTIFACT_RELEASE_IN_PAPER",
                          "AI_MODEL_GENERIC"],
        "build_receipt": "bfs/formal/palomar/ordinary-arxiv-citation-review-205.json",
    },
    "lexbfs": {
        "source": "bfs_paper/dynlexbfs-arxiv-source-slop-cleaned-2026-11-25.zip",
        "report": f"{AUDIT_DIR}/lexbfs-current-static.json",
        "main": "dynlexbfs.tex",
        "citation_keys": 22,
        "citation_occurrences": 45,
        "archive_members": 9,
        "false_path_lines": [1469, 1471, 1695],
        "real_blockers": ["ARTIFACT_GITHUB_IN_PAPER", "ARTIFACT_GITHUB_IN_COMMENTS",
                          "ARTIFACT_GITHUB_METADATA", "ARTIFACT_PIN"],
        "build_receipt": f"{AUDIT_DIR}/lexbfs-slop-cleaned-build.json",
    },
}


def digest(relative: str) -> str:
    return hashlib.sha256((ROOT / relative).read_bytes()).hexdigest()


def one_paper(spec: dict) -> dict:
    report = json.loads((ROOT / spec["report"]).read_text(encoding="utf-8"))
    source_path = (ROOT / spec["source"]).resolve()
    if Path(report["input"]).resolve() != source_path or Path(report["archive"]["input"]).resolve() != source_path:
        raise ValueError(f"auditor report is not for current {spec['main']} ZIP")
    summary = report["summary"]
    for key in ("citation_keys", "citation_occurrences", "archive_members"):
        if summary[key] != spec[key]:
            raise ValueError(f"current {spec['main']} {key} changed")
    findings = report["findings"]
    blockers = [item for item in findings if item["severity"] == "BLOCKER"]
    false_codes = Counter({"ARCHIVE_CODE_OR_ARTIFACT": 1,
                           "ARCHIVE_UNEXPECTED_FILE": 1,
                           "SOURCE_HYGIENE": len(spec["false_path_lines"])})
    if Counter(item["code"] for item in blockers) != false_codes + Counter(spec["real_blockers"]):
        raise ValueError(f"unexpected auditor blocker set for {spec['main']}")
    if len(blockers) != summary["blockers"]:
        raise ValueError("auditor summary disagrees with finding list")
    with zipfile.ZipFile(ROOT / spec["source"]) as archive:
        if archive.testzip() is not None:
            raise ValueError("corrupt current source ZIP")
        names = archive.namelist()
        if len(names) != spec["archive_members"] or len(names) != len(set(names)):
            raise ValueError("unexpected archive members")
        if (not report["archive"]["allowlist_matches"]
                or [item["path"] for item in report["archive"]["members"]] != names):
            raise ValueError("auditor archive inventory disagrees with exact ZIP")
        readme = json.loads(archive.read("00README.json"))
        if (readme.get("spec_version"), readme.get("texlive_version"),
            readme.get("process", {}).get("compiler")) != (1, "2025", "pdflatex"):
            raise ValueError("unrecognized arXiv processor-control file")
        if readme.get("sources") != [{"usage": "toplevel", "filename": spec["main"]}]:
            raise ValueError("wrong arXiv top-level source")
        lines = archive.read(spec["main"]).decode("utf-8").splitlines()
        for line_number in spec["false_path_lines"]:
            line = lines[line_number - 1]
            if "\\{" not in line or ":" not in line or not any(c in line for c in ("$", "\\sigma")):
                raise ValueError(f"machine-local-path false positive changed: {line_number}")
    build = json.loads((ROOT / spec["build_receipt"]).read_text(encoding="utf-8"))
    if spec["main"] == "dynamicbfs.tex":
        if (build["current_source_zip_sha256"] != digest(spec["source"])
                or not build["build"]["fresh_bbl_matches_shipped"]):
            raise ValueError("ordinary clean-build evidence does not bind the ZIP")
    elif (build["new_zip_sha256"] != digest(spec["source"])
          or not build["fresh_bbl_byte_equal_to_shipped"]):
        raise ValueError("LexBFS clean-build evidence does not bind the ZIP")
    return {
        "source_zip": spec["source"], "source_zip_sha256": digest(spec["source"]),
        "raw_report": spec["report"], "raw_report_sha256": digest(spec["report"]),
        "auditor_reported_blockers": len(blockers),
        "documented_false_positives": {
            "arxiv_00README_json": 2,
            "tex_set_notation_not_machine_paths": spec["false_path_lines"],
        },
        "remaining_auditor_blocker_codes": spec["real_blockers"],
        "remaining_auditor_blocker_count": len(spec["real_blockers"]),
        "citation_keys": spec["citation_keys"],
        "citation_occurrences": spec["citation_occurrences"],
        "clean_build_receipt": spec["build_receipt"],
        "clean_build_receipt_sha256": digest(spec["build_receipt"]),
    }


def render() -> dict:
    prior = json.loads((ROOT / "bfs/formal/palomar/arxiv-submission-audit-180.json").read_text(encoding="utf-8"))
    if digest(AUDITOR) != prior["auditor_script_sha256"]:
        raise ValueError("recovered auditor differs from the earlier recorded script")
    return {
        "date": "2026-11-25",
        "status": "current_private_static_preflight_not_submission_ready",
        "auditor_script": AUDITOR,
        "auditor_script_sha256": digest(AUDITOR),
        "newer_downloads_skill_archives_available": False,
        "arxiv_00README_spec": "https://info.arxiv.org/help/00README.html",
        "ordinary": one_paper(PAPERS["ordinary"]),
        "lexbfs": one_paper(PAPERS["lexbfs"]),
        "scope_limit": "Static findings and clean-build receipts only; no public artifact, author-controlled metadata, rights, independent referee or protected Palomar verdict is inferred.",
        "arxiv_upload_or_ci_dispatched": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("current arXiv static preflight receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("current private arXiv static preflight: OK")


if __name__ == "__main__":
    main()
