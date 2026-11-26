"""Render the current paper-claim summary from the preserved JSON ledger.

The JSON deliberately retains earlier row statuses and development notes. This
renderer uses the explicit current closure fields and checks their evidence.
"""

from __future__ import annotations

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path

from evidence_storage import load_retired_checkout, read_checkout_evidence

ROOT = Path(__file__).resolve().parents[2]
LEDGER = ROOT / "bfs/COMPLETION_LEDGER.json"
OUTPUT = ROOT / "bfs/COMPLETION_CLAIMS.md"
HISTORY_MARKER = "<!-- HISTORICAL DEVELOPMENT NOTES: earlier statuses below are not current -->"
HISTORY_BODY_MARKER = "<!-- ORIGINAL ROUND NOTES -->"
ARCHIVED = "https://github.com/GregoryMorse/dyngraph/blob/92cd975b527a3b929e08e54ff482ac21979ecdf2/"
retired_checkout = cache(load_retired_checkout)


def checked_link(path: str, digest: str | None = None) -> str:
    target = ROOT / path
    retired = retired_checkout()
    archive = path in retired and not target.is_file()
    raw = read_checkout_evidence(target, retired)
    if digest and hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"evidence hash mismatch: {path}")
    location = ARCHIVED + path if archive else target.relative_to(ROOT / 'bfs').as_posix()
    return f"[{target.name}]({location})"


def claim_evidence(claim: dict) -> str:
    if not claim["required_for_paper_formalization"]:
        return "—"
    evidence = claim.get("current_lean_evidence")
    if evidence:
        path = evidence.get("receipt") or evidence.get("primary_replay_receipt")
        digest = evidence.get("receipt_sha256")
        names = evidence.get("declarations", [])
    else:
        closure = claim.get("mathematical_closure_evidence", [])
        if not closure:
            raise ValueError(f"required claim has no current evidence: {claim['id']}")
        evidence = closure[0]
        path = evidence["kernel_result"]
        digest = evidence.get("kernel_result_sha256")
        names = [evidence["theorem"]]
    link = checked_link(path, digest)
    return f"{link}; `{names[0]}`" if names else link


def current_status(claim: dict) -> str:
    if not claim["required_for_paper_formalization"]:
        return claim["scope_class"].replace("_", " ")
    if not claim.get("mathematical_claim_complete"):
        return "OPEN"
    scope = claim.get("paper_scope_status")
    if scope == "definition_reconciled_in_current_mathematical_model":
        return "definition reconciled"
    if scope == "proved_for_corrected_component_accounting":
        return "corrected claim proved"
    if scope == "proved_by_current_mathematical_development":
        return "proved"
    raise ValueError(f"unrecognized current closure: {claim['id']}: {scope}")


def old_notes() -> str:
    old = OUTPUT.read_text(encoding="utf-8")
    if HISTORY_BODY_MARKER in old:
        return old.split(HISTORY_BODY_MARKER, 1)[1].lstrip("\n")
    marker = "## Current checked mathematical component"
    if marker not in old:
        raise ValueError("historical notes boundary not found")
    return marker + old.split(marker, 1)[1]


def render(ledger: dict, ledger_sha: str) -> str:
    claims = ledger["paper_claims"]
    obligations = ledger["delivery_obligations"]
    closures = {entry["id"]: entry for entry in ledger["major_obligation_closures"]}
    required = [claim for claim in claims if claim["required_for_paper_formalization"]]
    proved = [claim for claim in required if claim.get("mathematical_claim_complete")]
    exited = [task for task in obligations if task["status"] == "proved_mathematical_obligation_exit"]
    counts = ledger["counts"]
    if (len(claims), len(required), len(proved), len(obligations), len(exited)) != (
        counts["original_claim_rows"], counts["required_mathematical_rows"],
        counts["newly_proved_claims"], counts["major_mathematical_obligations"],
        counts["completed_major_mathematical_obligations"],
    ):
        raise ValueError("advertised completion counts differ from row statuses")

    ordinary = checked_link(ledger["current_acceptance"]["ordinary_receipt"])
    lexbfs = checked_link(ledger["current_acceptance"]["lexbfs_receipt"])
    source_alignment = checked_link("bfs/verification/current_manuscript_alignment_empirical_20261125.json")
    current_environments = checked_link("bfs/verification/current_claim_environments_empirical_20261125.json")
    lines = [
        "# Mathematical paper-claim ledger", "",
        f"Current mathematical scope: **{len(proved)}/{len(required)} required rows** and "
        f"**{len(exited)}/{len(obligations)} major obligation exits** for the two corrected manuscripts.",
        f"Source: [COMPLETION_LEDGER.json](COMPLETION_LEDGER.json), SHA-256 `{ledger_sha}`. "
        f"Final whole-source receipts: ordinary BFS {ordinary}; LexBFS {lexbfs}.", "",
        f"The latest private manuscript edits are compared with their preceding proof-aligned "
        f"source ZIPs in {source_alignment}. The current labeled theorem, definition, remark "
        f"and algorithm blocks are mapped to ledger rows in {current_environments}; "
        "five current blocks differ from the ledger's preserved earlier literal text.", "",
        "The old `claim`, `source_location`, `status`, `missing_obligation`, and dated component "
        "fields in the JSON preserve earlier snapshots. The `mathematical_claim_complete`, `paper_scope_status`, "
        "`current_lean_evidence` and `mathematical_closure_evidence` fields support the current rows below. "
        "The linked evidence files exist; their recorded hashes are checked by the renderer.", "",
        "This is mathematical verification under the stated paper models. The conjecture and "
        "prototype/host-language tasks remain outside that proof claim. Palomar's protected checker, "
        "public pins, hosted CI, corrected public arXiv version, independent human referee, and "
        "author-controlled metadata/rights remain publication gates.", "",
        "| Claim | Role | Round | Current mathematical status | Evidence |",
        "| --- | --- | --- | --- | --- |",
    ]
    for claim in claims:
        lines.append(f"| {claim['id']} | {claim['scope_class']} | "
                     f"{claim.get('paper_round') or 'separate'} | {current_status(claim)} | "
                     f"{claim_evidence(claim)} |")
    lines.extend(["", "## Major mathematical obligation exits", "",
                  "| Obligation | Current status | Exit evidence |",
                  "| --- | --- | --- |"])
    for task in obligations:
        closure = closures.get(task["id"])
        if task["status"] == "proved_mathematical_obligation_exit" and not closure:
            raise ValueError(f"proved obligation lacks closure: {task['id']}")
        if closure and closure.get("component_evidence"):
            item = closure["component_evidence"]
            evidence = checked_link(item["path"], item["sha256"])
        elif closure and task["id"] == "S08.kernel":
            receipts = [closure[paper]["receipt"] for paper in ("ordinary_bfs", "lexbfs")]
            evidence = ", ".join(checked_link(item["path"], item["sha256"]) for item in receipts)
        else:
            evidence = "—"
        status = "proved" if closure else "OPEN"
        lines.append(f"| {task['id']} | {status} | {evidence} |")
    lines.extend(["", HISTORY_MARKER,
                  "The following notes record earlier proof rounds. Their words ‘current’ and ‘open’ "
                  "describe those dated rounds, not the closure table above.", "",
                  HISTORY_BODY_MARKER, "", old_notes().rstrip(), ""])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="fail if the rendered file is stale")
    args = parser.parse_args()
    data = LEDGER.read_bytes()
    result = render(json.loads(data), hashlib.sha256(data).hexdigest())
    if args.check:
        if OUTPUT.read_text(encoding="utf-8") != result:
            raise SystemExit("COMPLETION_CLAIMS.md is stale")
    else:
        OUTPUT.write_text(result, encoding="utf-8", newline="\n")
    print("current mathematical claim summary and evidence: OK")


if __name__ == "__main__":
    main()
