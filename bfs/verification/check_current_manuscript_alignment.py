"""Check the final private paper edits against proof-aligned source ZIPs.

The input ZIPs stay in the ignored paper folder. The public receipt contains
only hashes, environment counts and a description of the two exact edits.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "bfs/verification/current_manuscript_alignment_20261125.json"
KINDS = ("theorem", "lemma", "proposition", "corollary", "definition", "conjecture", "algorithm")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def archive_pair(previous: str, current: str, tex: str, live: str) -> tuple[dict, str, str]:
    a_path, b_path = ROOT / previous, ROOT / current
    with ZipFile(a_path) as a, ZipFile(b_path) as b:
        require(a.testzip() is None and b.testzip() is None, "archive member CRC failed")
        names = a.namelist()
        require(names == b.namelist() and len(names) == len(set(names)), "archive member set changed")
        changed = [name for name in names if a.read(name) != b.read(name)]
        old_bytes, new_bytes = a.read(tex), b.read(tex)
    require((ROOT / live).read_bytes() == new_bytes, f"live TeX differs from {current}")
    data = {
        "previous_zip": previous,
        "previous_zip_sha256": digest(a_path.read_bytes()),
        "current_zip": current,
        "current_zip_sha256": digest(b_path.read_bytes()),
        "current_live_tex": live,
        "previous_tex_sha256": digest(old_bytes),
        "current_tex_sha256": digest(new_bytes),
        "archive_members": len(names),
        "changed_members": changed,
        "math_environments": {},
    }
    old, new = old_bytes.decode("utf-8"), new_bytes.decode("utf-8")
    for kind in KINDS:
        pattern = re.compile(r"\\begin\{" + kind + r"\}.*?\\end\{" + kind + r"\}", re.S)
        before, after = pattern.findall(old), pattern.findall(new)
        require(len(before) == len(after), f"{tex}: {kind} environment count changed")
        data["math_environments"][kind] = {
            "count": len(after),
            "byte_identical": before == after,
            "current_sha256": digest("".join(after).encode()),
        }
    return data, old, new


def render() -> dict:
    lex, lex_old, lex_new = archive_pair(
        "bfs_paper/dynlexbfs-arxiv-source-review-citation-corrected-2026-11-25.zip",
        "bfs_paper/dynlexbfs-arxiv-source-slop-cleaned-2026-11-25.zip",
        "dynlexbfs.tex", "bfs_paper/dynlexbfs.tex",
    )
    ordinary, ordinary_old, ordinary_new = archive_pair(
        "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-2026-11-25.zip",
        "bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-frontier-2026-11-25.zip",
        "dynamicbfs.tex", "bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex",
    )
    lex_before = ("recovered by attaching each node's label vertex as its first leaf\n"
                  "child --- a trivial linear conversion.")
    lex_after = ("recovered in linear time by attaching each node's label vertex as its\n"
                 "first leaf child.")
    require(lex_old.count(lex_before) == 1, "old slice-tree wording missing or duplicated")
    require(lex_old.replace(lex_before, lex_after) == lex_new, "unexpected LexBFS TeX change")
    require(lex["changed_members"] == ["dynlexbfs.tex"], "unexpected LexBFS ZIP member change")
    require(all(entry["byte_identical"] for kind, entry in lex["math_environments"].items()
                if kind != "definition"), "LexBFS mathematical environment changed")
    lex_definitions = re.compile(r"\\begin\{definition\}.*?\\end\{definition\}", re.S)
    a_defs, b_defs = lex_definitions.findall(lex_old), lex_definitions.findall(lex_new)
    require(sum(a != b for a, b in zip(a_defs, b_defs, strict=True)) == 1,
            "LexBFS definition changes are not limited to one block")
    lex["edit"] = ("One slice-tree definition replaces 'a trivial linear conversion' with "
                   "'recovered in linear time'; the attachment rule and linear-time assertion remain.")

    ordinary_before = ("These reachability and component-query guarantees do not assert maintenance\n"
                       "of an explicit BFST and BFS numbering.\n")
    ordinary_added = ("In a separate prediction model, Khan, Verma and Lohiya maintain BFS-tree\n"
                      "parents and levels under fully dynamic updates, with bounds expressed in\n"
                      "prediction-error measures~\\cite{KhanVL26}. Their model uses predicted\n"
                      "updates, and their stated output does not include our explicit BFS numbering.\n")
    require(ordinary_old.count(ordinary_before) == 1, "old ordinary related-work anchor missing")
    require(ordinary_old.replace(ordinary_before, ordinary_before + ordinary_added) == ordinary_new,
            "unexpected ordinary TeX change")
    require(ordinary["changed_members"] == ["dynamicbfs.tex", "dynamicbfs.bib", "dynamicbfs.bbl"],
            "unexpected ordinary ZIP member change")
    require(all(entry["byte_identical"] for entry in ordinary["math_environments"].values()),
            "ordinary mathematical environment changed")
    ordinary["edit"] = ("One related-work paragraph adds the prediction-model citation; theorem and "
                        "algorithm environments are byte-identical. BibTeX and BBL were regenerated.")

    ledger = json.loads((ROOT / "bfs/COMPLETION_LEDGER.json").read_text(encoding="utf-8"))
    row = next(item for item in ledger["paper_claims"] if item["id"] == "LEX:prop:proj")
    bridge = row["mathematical_closure_evidence"][0]
    source = ROOT / bridge["source"]
    require(digest(source.read_bytes()) == bridge["source_sha256"], "slice projection proof source changed")
    require(bridge["theorem"] == "DynamicLexBFS.PaperProjection.projection_correct_words",
            "slice projection theorem mapping changed")
    return {
        "date": "2026-11-25",
        "status": "exact_post_proof_manuscript_edits_reconciled",
        "scope": "Compares the current private source ZIPs and live TeX with their immediately preceding proof-aligned candidates; does not rerun Lean or make a publication verdict",
        "lexbfs": lex,
        "ordinary_bfs": ordinary,
        "slice_projection_bridge": {
            "theorem": bridge["theorem"],
            "source": bridge["source"],
            "source_sha256": bridge["source_sha256"],
            "kernel_result": bridge["kernel_result"],
        },
        "unchanged_proof_source": True,
        "limitation": "The assertion of equivalent slice-tree wording is an editorial source comparison. The listed earlier whole-source receipts keep their original dates and inputs; this is not a fresh kernel run on modified Lean sources.",
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2, ensure_ascii=False) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("manuscript alignment receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("current manuscript/proof statement alignment: OK")


if __name__ == "__main__":
    main()
