"""Merge exact campaign checkpoints without shortening or changing any prefix.

This performs no enumeration. It also mechanically synchronizes catalogue
nterms/bterms, leaving counting functions and standalone PROGRAMs unchanged.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from rfg_enum.core import OEIS_PROPOSALS
from rfg_enum.bfile_campaign import GROUPS, POOLED_GROUPS, atomic_bytes, read_pairs, render_bfile


def data_window(values):
    rendered = ""
    count = 0
    for value in values:
        candidate = (rendered + ", " if rendered else "") + str(value)
        if len(candidate) > 260 and count:
            break
        rendered = candidate
        count += 1
    return count, len(rendered)


def verify_prefix(old, new, label):
    overlap = min(len(old), len(new))
    if old[:overlap] != new[:overlap]:
        raise ValueError(f"Conflicting prefix: {label}")


def signature_without_writer(text):
    tree = ast.parse(text)
    tree.body = [node for node in tree.body
                 if not isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef))
                 or node.name != "write_oeis_bfiles"]
    return ast.dump(tree, include_attributes=False)


def updated_core(text, records):
    tree = ast.parse(text)
    if any(isinstance(node, ast.FunctionDef) and node.name == "_configure_oeis_term_limits" for node in tree.body):
        # Runtime presentation depths come from the merged sequence catalogue;
        # leave audited whole-record AST fingerprints intact.
        return text
    node = next(node for node in tree.body if isinstance(node, ast.Assign)
                and any(isinstance(t, ast.Name) and t.id == "OEIS_PROPOSALS" for t in node.targets))
    lines = text.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    replacements = []
    seen = set()
    for call in node.value.elts:
        fields = {kw.arg: kw.value for kw in call.keywords}
        key = ast.literal_eval(fields["key"])
        seen.add(key)
        for field in ("nterms", "bterms"):
            value = fields[field]
            start = offsets[value.lineno - 1] + value.col_offset
            end = offsets[value.end_lineno - 1] + value.end_col_offset
            if not text[start:end].isdigit():
                raise ValueError(f"Not a simple numeric metadata field: {key}/{field}")
            replacements.append((start, end, str(records[key][field])))
    if seen != set(records):
        raise ValueError("Metadata update does not cover the catalogue exactly")
    for start, end, value in sorted(replacements, reverse=True):
        text = text[:start] + value + text[end:]
    compile(text, "core.py", "exec")
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkpoint", type=Path, action="append", required=True,
                        help="Directory containing sequence_data.extended.json and bfile_campaign_report.json")
    parser.add_argument("--prepared-core", type=Path,
                        help="Reviewed writer-only core patch; all other AST nodes must match the live source")
    parser.add_argument("--install", action="store_true")
    args = parser.parse_args()
    catalogue_path = ROOT / "rfg_enum/sequence_data.json"
    catalogue = json.loads(catalogue_path.read_text(encoding="utf-8"))
    original = {key: list(row["terms"]) for key, row in catalogue["families"].items()}
    state = {key: list(values) for key, values in original.items()}
    rows = {}
    previous_report_path = ROOT / "rfg_enum/bfile_generation_report.json"
    previous_rows = json.loads(previous_report_path.read_text())["families"] if previous_report_path.exists() else {}
    for p in OEIS_PROPOSALS:
        key = p["key"]
        if catalogue["families"][key]["offset"] != p["offset"]:
            raise ValueError(f"Catalogue offset mismatch: {key}")
        for directory in (ROOT / "oeis", ROOT / "rfg_enum/bfiles"):
            names = [f"b_{key}.txt"] + ([f"b{p['oeis_id'][1:]}.txt"] if p.get("oeis_id") else [])
            for name in names:
                pairs = read_pairs(directory / name)
                if [n for n, _ in pairs] != list(range(p["offset"], p["offset"] + len(pairs))):
                    raise ValueError(f"Existing b-file gap/offset: {directory / name}")
                values = [v for _, v in pairs]
                verify_prefix(state[key], values, directory / name)
                if len(values) > len(state[key]):
                    state[key] = values
        rows[key] = {"oeis_id": p.get("oeis_id"), "offset": p["offset"],
                     "previous_terms": previous_rows.get(key, {}).get("previous_terms", len(state[key])), "runs": [],
                     "upload_hold": "Corrected offset 0 must match the accepted OEIS entry before upload"
                     if p.get("oeis_published_offset") is not None else None}
    campaigns = []
    for directory in args.checkpoint:
        source = json.loads((directory / "sequence_data.extended.json").read_text())
        report = json.loads((directory / "bfile_campaign_report.json").read_text())
        campaigns.append({"directory": str(directory), "policy": report["policy"],
                          "finished": report.get("finished", False), "backends": report["backends"]})
        for backend in campaigns[-1]["backends"].values():
            if backend.get("returncode", 0) != 0 and backend.get("stop") == "complete":
                backend["stop"] = f"worker_exit_{backend['returncode']}"
        for p in OEIS_PROPOSALS:
            key = p["key"]
            candidate = source["families"][key]
            if candidate["offset"] != p["offset"]:
                raise ValueError(f"Checkpoint offset mismatch: {key}")
            values = list(candidate["terms"])
            verify_prefix(state[key], values, f"{directory}/{key}")
            if len(values) > len(state[key]):
                state[key] = values
            run = dict(report["families"][key])
            grouping = POOLED_GROUPS if report["policy"].get("pooled_hours_per_sequence") else GROUPS
            name = next(name for name, keys in grouping if key in keys)
            backend = campaigns[-1]["backends"].get(name, {})
            if backend.get("returncode", 0) != 0 and run.get("stop") == "retained_verified_prefix":
                run["stop"] = backend["stop"]
            if run.get("recomputed_prefix_terms") or run.get("new_terms") or run.get("stop") != "retained_verified_prefix":
                rows[key]["runs"].append(dict(run, checkpoint=str(directory)))
    writes = {}
    for p in OEIS_PROPOSALS:
        key, values = p["key"], state[p["key"]]
        if any(not isinstance(v, int) or isinstance(v, bool) or v < 0 or len(str(v)) > 990 for v in values):
            raise ValueError(f"Noninteger/negative/oversize term: {key}")
        row = rows[key]
        row.update(terms=len(values), bterms=len(values), max_n=p["offset"] + len(values) - 1,
                   additional_terms=len(values) - row["previous_terms"],
                   last_digits=len(str(values[-1])))
        row["nterms"], row["data_characters"] = data_window(values)
        content = render_bfile(key, p, values)
        if len(content) > 8_000_000:
            raise ValueError(f"Upload-size limit: {key}")
        row["sha256"] = hashlib.sha256(content).hexdigest()
        names = [f"b_{key}.txt"] + ([f"b{p['oeis_id'][1:]}.txt"] if p.get("oeis_id") else [])
        for name in names:
            writes[ROOT / "oeis" / name] = content
        catalogue["families"][key].update(terms=values, bterms=len(values), nterms=row["nterms"])
        if p.get("oeis_id"):
            catalogue["families"][key].update(oeis_id=p["oeis_id"], oeis_status=p.get("oeis_status"))
    core_path = ROOT / "rfg_enum/core.py"
    live_bytes = core_path.read_bytes()
    prepared = (args.prepared_core.read_bytes() if args.prepared_core else live_bytes).decode("utf-8")
    if signature_without_writer(prepared) != signature_without_writer(live_bytes.decode("utf-8")):
        raise ValueError("Prepared core patch changes code outside the reviewed b-file writer")
    replacement = updated_core(prepared, rows).encode("utf-8")
    report = {"generated": "2026-10-10", "families": rows, "campaigns": campaigns,
              "families_total": len(rows), "assigned_total": sum(bool(r["oeis_id"]) for r in rows.values()),
              "extended_total": sum(r["additional_terms"] > 0 for r in rows.values()),
              "not_a_Lean_runtime_certificate": True,
              "core_before_sha256": hashlib.sha256(live_bytes).hexdigest(),
              "core_after_sha256": hashlib.sha256(replacement).hexdigest()}
    summary = ["OEIS b-file inventory (exact retained prefixes plus checked recurrence extensions).",
               "No file was shortened. Time/memory exhaustion is not a mathematical limit.",
               "Terms stop before 991 digits or an 8 MB file. Local generation is not performed.",
               "Assigned upload names are bNNNNNN.txt; unassigned families retain b_<key>.txt.",
               "A400124: hold upload until the accepted offset is corrected to 0.", "",
               "ID       range       terms  +new  DATA chars  stop reason / family"]
    for key, row in rows.items():
        stop = row["runs"][-1]["stop"] if row["runs"] else "retained_prefix"
        summary.append(f"{row['oeis_id'] or 'unassigned':10} {row['offset']}..{row['max_n']:<5} {row['terms']:5} {row['additional_terms']:5} {row['data_characters']:11}  {stop}: {key}")
    print("\n".join(summary))
    print(f"PLAN: {len(writes)} b-files, {report['extended_total']} families extended")
    if not args.install:
        return
    if core_path.read_bytes() != live_bytes:
        raise ValueError("core.py changed during preparation; retry instead of overwriting")
    for path, content in writes.items():
        if path.exists():
            backup = ROOT / "oeis/.bfile_backups_20261010" / path.name
            if not backup.exists():
                atomic_bytes(backup, path.read_bytes())
        atomic_bytes(path, content)
    backup = ROOT / "oeis/.bfile_backups_20261010/sequence_data.original.json"
    if not backup.exists():
        atomic_bytes(backup, catalogue_path.read_bytes())
    atomic_bytes(catalogue_path, (json.dumps(catalogue, indent=1) + "\n").encode("utf-8"))
    atomic_bytes(core_path, replacement)
    atomic_bytes(ROOT / "rfg_enum/bfile_generation_report.json", (json.dumps(report, indent=2) + "\n").encode("utf-8"))
    atomic_bytes(ROOT / "oeis/BFILE_SUMMARY.txt", ("\n".join(summary) + "\n").encode("ascii"))
    archive = ROOT / "oeis/oeis_bfiles_20261010.zip"
    with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED) as package:
        for p in OEIS_PROPOSALS:
            row = rows[p["key"]]
            name = f"b{p['oeis_id'][1:]}.txt" if p.get("oeis_id") else f"b_{p['key']}.txt"
            area = "hold_offset_correction" if row["upload_hold"] else ("assigned" if p.get("oeis_id") else "future_unassigned")
            package.write(ROOT / "oeis" / name, f"{area}/{name}")
        package.write(ROOT / "oeis/BFILE_SUMMARY.txt", "BFILE_SUMMARY.txt")
    print(f"INSTALLED: {archive}")


if __name__ == "__main__":
    main()
