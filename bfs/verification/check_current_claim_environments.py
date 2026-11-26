"""Bind current private TeX environments to the historical claim ledger.

The public receipt contains hashes and labels, never manuscript bodies. The
legacy `claim` strings in COMPLETION_LEDGER.json remain unchanged evidence of
the earlier source snapshot. This check identifies every current environment
whose text differs and records its current source line and digest.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "bfs/verification/current_claim_environments_20261125.json"
LEDGER = ROOT / "bfs/COMPLETION_LEDGER.json"
PAPERS = {
    "LEX": (
        "bfs_paper/dynlexbfs.tex",
        "bfs_paper/dynlexbfs-arxiv-source-slop-cleaned-2026-11-25.zip",
        "dynlexbfs.tex",
    ),
    "BFS": (
        "bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex",
        "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-frontier-2026-11-25.zip",
        "dynamicbfs.tex",
    ),
}
PATTERN = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|conjecture|algorithm|remark)\}"
    r".*?\\end\{\1\}",
    re.S,
)
LABEL = re.compile(r"\\label\{([^}]+)\}")
CHANGED_LEGACY_CLAIMS = {
    "LEX:context:rem:conventions",
    "LEX:prop:verify",
    "LEX:context:def:slicetree",
    "LEX:lem:aux",
    "BFS:revised:accounting",
}
ALGORITHM_CLAIMS = {
    "LEX:alg:update": ["LEX:thm:correct", "LEX:thm:complexity", "LEX:extra:setup"],
    "BFS:alg:inc-bfs-add-edge": [f"BFS:{n:02}" for n in range(21, 26)],
    "BFS:alg:inc-owner": [f"BFS:{n:02}" for n in range(21, 26)],
    "BFS:alg:dec-prescan": [f"BFS:{n:02}" for n in range(26, 31)],
    "BFS:alg:dec-bfs-remove-edge": [f"BFS:{n:02}" for n in range(26, 31)],
}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def claim_id(paper: str, kind: str, labels: list[str], block: str) -> str:
    if kind == "algorithm":
        if len(labels) != 1:
            raise ValueError(f"{paper} algorithm has {len(labels)} labels")
        return paper + ":" + labels[0]
    if paper == "BFS":
        if kind != "theorem" or labels != ["thm:work-accounting"]:
            raise ValueError("unexpected ordinary BFS labeled environment")
        return "BFS:revised:accounting"
    if kind == "remark" and not labels:
        if "[determinism and differential validation]" in block:
            return "LEX:context:remark-6"
        if "[cost of the correction]" in block:
            return "LEX:context:remark-9"
        raise ValueError("unmapped unlabeled LexBFS remark")
    if len(labels) != 1:
        raise ValueError(f"LEX {kind} has {len(labels)} labels")
    prefix = "LEX:context:" if kind in {"definition", "remark"} else "LEX:"
    return prefix + labels[0]


def render() -> dict:
    ledger_bytes = LEDGER.read_bytes()
    ledger = json.loads(ledger_bytes)
    rows = {row["id"]: row for row in ledger["paper_claims"]}
    expected_lex = {
        key for key in rows
        if re.match(r"LEX:(?:lem|thm|prop|cor|conj):", key)
        or key.startswith("LEX:context:")
    }
    if len(rows) != len(ledger["paper_claims"]) or len(expected_lex) != 33:
        raise ValueError("claim ledger IDs changed")
    result: dict = {
        "date": "2026-11-25",
        "status": "current_labeled_environments_mapped_to_legacy_claim_rows",
        "legacy_ledger": "bfs/COMPLETION_LEDGER.json",
        "legacy_ledger_sha256": sha(ledger_bytes),
        "papers": {},
        "changed_legacy_claim_ids": [],
        "algorithm_group_map": {},
        "scope": "Exact current source/ZIP, label and body-hash comparison; proof correspondence remains in the claim maps and kernel receipts",
    }
    seen: set[str] = set()
    seen_algorithms: set[str] = set()
    changed: set[str] = set()
    for paper, (tex_path, zip_path, member) in PAPERS.items():
        live = (ROOT / tex_path).read_bytes()
        with ZipFile(ROOT / zip_path) as archive:
            if archive.testzip() is not None:
                raise ValueError(f"ZIP CRC failure: {zip_path}")
            if archive.read(member) != live:
                raise ValueError(f"live TeX differs from ZIP: {tex_path}")
        source = live.decode("utf-8")
        records = []
        for match in PATTERN.finditer(source):
            block, kind = match.group(0), match.group(1)
            labels = LABEL.findall(block)
            key = claim_id(paper, kind, labels, block)
            entry = {
                "kind": kind,
                "label": labels[0] if labels else None,
                "line": source.count("\n", 0, match.start()) + 1,
                "body_sha256": sha(block.encode("utf-8")),
            }
            if kind == "algorithm":
                if key not in ALGORITHM_CLAIMS or key in seen_algorithms:
                    raise ValueError(f"unexpected/duplicate algorithm: {key}")
                claims = ALGORITHM_CLAIMS[key]
                if not all(rows[id]["mathematical_claim_complete"] for id in claims):
                    raise ValueError(f"algorithm group has open claim: {key}")
                seen_algorithms.add(key)
                entry["dependent_claim_ids"] = claims
                result["algorithm_group_map"][key] = claims
            else:
                if key not in rows or key in seen:
                    raise ValueError(f"unexpected/duplicate claim environment: {key}")
                row = rows[key]
                if row["required_for_paper_formalization"] and not row["mathematical_claim_complete"]:
                    raise ValueError(f"required claim has no mathematical closure: {key}")
                exact = block == row["claim"]
                if not exact:
                    changed.add(key)
                seen.add(key)
                entry.update(
                    ledger_claim_id=key,
                    legacy_claim_sha256=sha(row["claim"].encode("utf-8")),
                    matches_legacy_claim=exact,
                    required_for_paper_formalization=row["required_for_paper_formalization"],
                )
            records.append(entry)
        result["papers"][paper] = {
            "live_tex": tex_path,
            "live_tex_sha256": sha(live),
            "source_zip": zip_path,
            "source_zip_sha256": sha((ROOT / zip_path).read_bytes()),
            "mapped_environments": records,
        }
    if seen != expected_lex | {"BFS:revised:accounting"}:
        raise ValueError(f"environment/ledger row mismatch: {sorted(seen ^ (expected_lex | {'BFS:revised:accounting'}))}")
    if seen_algorithms != set(ALGORITHM_CLAIMS):
        raise ValueError("algorithm set changed")
    if changed != CHANGED_LEGACY_CLAIMS:
        raise ValueError(f"legacy/current claim changes need review: {sorted(changed ^ CHANGED_LEGACY_CLAIMS)}")
    result["changed_legacy_claim_ids"] = sorted(changed)
    result["counts"] = {
        "mapped_claim_environments": len(seen),
        "exact_legacy_claim_bodies": len(seen) - len(changed),
        "reviewed_current_body_changes": len(changed),
        "algorithm_environments": len(seen_algorithms),
    }
    result["limitation"] = (
        "The stored ledger claim strings are the preserved older snapshot. "
        "Five current TeX blocks differ; this receipt pins their actual hashes "
        "and does not by itself prove semantic equivalence or a Palomar pass."
    )
    return result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("current environment crosswalk receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("current labeled theorem/definition/algorithm environments: mapped")


if __name__ == "__main__":
    main()
