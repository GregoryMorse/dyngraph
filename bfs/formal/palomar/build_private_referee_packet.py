"""Build a small private BFS/LexBFS referee packet with direct links intact.

This is an ignored paper-folder handoff, not a public recovery archive or
an arXiv upload. It includes the existing source-only proof candidates.
"""

from __future__ import annotations

import argparse
from io import BytesIO
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile


ROOT = Path(__file__).resolve().parents[3]
BRIEF = ROOT / "bfs_paper/palomar_review_metadata/REVIEWER_BRIEF.md"
PACKAGING = ROOT / "bfs/PALOMAR_PACKAGING.md"
OUT = ROOT / "bfs_paper/palomar_review_metadata/referee_packet_empirical_2026-11-25.zip"
RECEIPT = ROOT / "bfs/formal/palomar/private-referee-packet-214.json"
SOURCE_CANDIDATES = ROOT / "bfs/formal/palomar/local-source-candidates-210.json"
STAGED_CANDIDATES = ROOT / "bfs/formal/palomar/candidate-staging-213.json"
EXTRA = (
    "bfs/COMPLETION_CLAIMS.md",
    "bfs/COMPLETION_LEDGER.json",
    "bfs/SPEC.md",
    "artifacts/dynlexbfs_code_candidate.zip",
    "bfs/verification/exhaustive_214_run.json",
    "bfs/formal/palomar/arxiv-current-static-207.json",
    "bfs/formal/palomar/arxiv-classification-209.json",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/ARXIV_CURRENT_STATIC_ADDENDUM.md",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/ARXIV_CLASSIFICATION_ADDENDUM.md",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/ordinary-citation-static.json",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/lexbfs-current-static.json",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/lexbfs-empirical-static.json",
    "bfs_paper/palomar_review_metadata/submission_audit_2026-11-25/LEXBFS_CITATION_LEDGER.md",
)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def links_in(source: Path) -> set[str]:
    data = source.read_text(encoding="utf-8")
    links = re.findall(r"\[[^\]]+\]\(([^)]+)\)", data)
    result = set()
    for link in links:
        if link.startswith(("https://", "http://", "#")):
            continue
        target = (source.parent / link).resolve()
        if not target.is_relative_to(ROOT.resolve()) or not target.is_file():
            raise ValueError(f"broken or out-of-tree reviewer link: {source}: {link}")
        result.add(target.relative_to(ROOT).as_posix())
    return result


def member_bytes() -> tuple[dict[str, bytes], int, int]:
    direct_brief = links_in(BRIEF)
    packaging_links = links_in(PACKAGING)
    paths = {BRIEF.relative_to(ROOT).as_posix(), PACKAGING.relative_to(ROOT).as_posix()}
    paths.update(direct_brief, packaging_links, EXTRA)
    candidate_receipt = json.loads(SOURCE_CANDIDATES.read_text(encoding="utf-8"))
    staged_receipt = json.loads(STAGED_CANDIDATES.read_bytes())
    proof_candidates = {}
    for paper, info in candidate_receipt["candidates"].items():
        source = ROOT / info["zip_path"]
        data = source.read_bytes()
        if sha(data) != info["zip_sha256"]:
            raise ValueError(f"proof candidate hash changed: {paper}")
        proof_candidates[f"proof_candidates/{paper}.zip"] = data
        staged = staged_receipt["candidates"][paper]
        if staged["source_zip_sha256"] != info["zip_sha256"]:
            raise ValueError(f"staged source package differs: {paper}")
        for name, key in (("formalization.yaml", "metadata_sha256"),
                          (".github/workflows/palomar.yml", "workflow_sha256")):
            configuration = subprocess.check_output([
                "git", "-C", str(ROOT / staged["path"]), "show",
                f"{staged['local_commit']}:{name}",
            ])
            if sha(configuration) != staged[key]:
                raise ValueError(f"staged Palomar configuration differs: {paper}/{name}")
            proof_candidates[f"proof_candidates/{paper}/{name}"] = configuration
    members = {path: (ROOT / path).read_bytes() for path in sorted(paths)}
    members.update(proof_candidates)
    index = (
        "# Private BFS and LexBFS referee packet\n\n"
        "Open [the reviewer brief](bfs_paper/palomar_review_metadata/REVIEWER_BRIEF.md) "
        "first. Its direct local links and the direct links in the Palomar packaging "
        "ledger resolve within this extracted packet.\n\n"
        "Secondary documents retain historical links that may lead outside this "
        "packet; the packet carries the current source candidates and the direct "
        "reviewer evidence.\n\n"
        "The two current PDFs, their arXiv source ZIPs, mathematical claim maps, "
        "completion ledger, static preflight, classification review, build receipts, and source-only proof "
        "candidates are included. The proof candidate ZIPs are "
        "[ordinary](proof_candidates/ordinary.zip) and "
        "[LexBFS](proof_candidates/lexbfs.zip); both pin Lean 4.35.0-rc3. "
        "Each candidate has its own staged configuration directory. For the local intake layout, "
        "extract each proof ZIP into its matching directory and keep the included "
        "`formalization.yaml` and `.github/workflows/palomar.yml` alongside the proof. "
        "The [staging receipt](bfs/formal/palomar/candidate-staging-213.json) gives the exact local commits. "
        "The [code supplement](artifacts/dynlexbfs_code_candidate.zip) is a "
        "separate candidate.\n\n"
        "The mathematical claim ledger reports 86/86 required rows and 17/17 "
        "major exits for the corrected paper models. Independently assess the "
        "paper-to-Lean statement bridges, especially the five changed claim "
        "blocks listed in the brief. A protected Palomar LexBFS NanoDa verdict, "
        "public immutable artifact pins, author-controlled metadata and an "
        "independent human report remain open.\n\n"
        "This private packet is for review. It is not an arXiv upload, public "
        "proof release, official Palomar run or record of completed human review.\n"
    ).encode("utf-8")
    members["INDEX.md"] = index
    # Verify every advertised direct link, including those in the generated index.
    for source, targets in ((BRIEF.relative_to(ROOT).as_posix(), direct_brief),
                            (PACKAGING.relative_to(ROOT).as_posix(), packaging_links)):
        if not targets.issubset(members):
            raise ValueError(f"packet omits direct links from {source}")
    index_targets = re.findall(r"\[[^\]]+\]\(([^)]+)\)", index.decode("utf-8"))
    if not set(index_targets).issubset(members):
        raise ValueError("packet index has an unresolved local link")
    return members, len(direct_brief), len(packaging_links)


def build() -> tuple[bytes, dict]:
    members, brief_links, packaging_links = member_bytes()
    handoff = json.loads((ROOT / "bfs/formal/palomar/referee-handoff-214.json").read_text(encoding="utf-8"))
    for item in (handoff["reviewer_brief"], *handoff["inputs"].values()):
        name = item["path"]
        if name not in members or sha(members[name]) != item["sha256"]:
            raise ValueError(f"packet differs from current referee handoff: {name}")
    ledger = json.loads(members["bfs/COMPLETION_LEDGER.json"])
    if (ledger["counts"]["newly_proved_claims"],
        ledger["counts"]["completed_major_mathematical_obligations"]) != (86, 17):
        raise ValueError("packet claim summary disagrees with current ledger")
    manifest = {name: {"sha256": sha(data), "bytes": len(data)}
                for name, data in sorted(members.items())}
    manifest_bytes = (json.dumps(manifest, indent=2) + "\n").encode("utf-8")
    members["MANIFEST.json"] = manifest_bytes
    stream = BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=6, allowZip64=True) as archive:
        for name, data in sorted(members.items()):
            info = zipfile.ZipInfo(name, date_time=(2026, 11, 25, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED,
                             compresslevel=6)
    encoded = stream.getvalue()
    with zipfile.ZipFile(BytesIO(encoded)) as archive:
        if archive.testzip() is not None or set(archive.namelist()) != set(members):
            raise ValueError("private referee ZIP round trip failed")
        recovered = json.loads(archive.read("MANIFEST.json"))
        if any(sha(archive.read(name)) != info["sha256"] or
               len(archive.read(name)) != info["bytes"]
               for name, info in recovered.items()):
            raise ValueError("private referee member hash mismatch")
    receipt = {
        "date": "2026-11-25",
        "status": "private_referee_packet_prepared_not_sent",
        "packet": OUT.relative_to(ROOT).as_posix(),
        "packet_sha256": sha(encoded),
        "packet_bytes": len(encoded),
        "members_excluding_manifest": len(manifest),
        "manifest_sha256": sha(manifest_bytes),
        "brief_direct_links_resolved": brief_links,
        "packaging_direct_links_resolved": packaging_links,
        "proof_candidates": {key: sha(value) for key, value in members.items()
                             if key.startswith("proof_candidates/")},
        "private_not_public_recovery_or_arxiv_archive": True,
        "human_referee_report_received": False,
        "public_proof_pins_or_protected_lexbfs_verdict": False,
    }
    return encoded, receipt


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded, receipt = build()
    receipt_bytes = (json.dumps(receipt, indent=2) + "\n").encode("utf-8")
    if args.check:
        if OUT.read_bytes() != encoded or RECEIPT.read_bytes() != receipt_bytes:
            raise SystemExit("private referee packet or receipt is stale")
    else:
        OUT.write_bytes(encoded)
        RECEIPT.write_bytes(receipt_bytes)
    print("private BFS/LexBFS referee packet: OK")


if __name__ == "__main__":
    main()
