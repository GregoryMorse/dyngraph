"""Check the two local source-only comparison ZIPs from the current commit."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

import package


ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / "bfs/formal/palomar/local-source-candidates-210.json"
FOLDER = ROOT / "tmp/bfs-palomar-current-210"
REVISION = "dd0d7c04df94455fe126a81a7cb70932299ff8fe"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def render() -> dict:
    revision = package.git("rev-parse", "--verify", REVISION + "^{commit}", text=True).strip()
    if revision != REVISION:
        raise ValueError("source commit does not match the pinned proof snapshot")
    candidates = {}
    for paper in ("ordinary", "lexbfs"):
        path = FOLDER / f"{paper}-palomar-{revision[:10]}.zip"
        with ZipFile(path) as archive:
            if archive.testzip() is not None:
                raise ValueError(f"corrupt source candidate: {paper}")
            members = archive.namelist()
            contents = {name: archive.read(name) for name in members}
        manifest = json.loads(contents["source-manifest.json"])
        if manifest["revision"] != revision or manifest["paper"] != paper:
            raise ValueError(f"wrong source commit or paper: {paper}")
        if set(manifest["files"]) != set(contents) - {"source-manifest.json"}:
            raise ValueError(f"source-manifest coverage mismatch: {paper}")
        if any(sha(contents[name]) != expected
               for name, expected in manifest["files"].items()):
            raise ValueError(f"source-manifest hash mismatch: {paper}")
        lean = {name: data for name, data in contents.items() if name.endswith(".lean")}
        largest = max(lean, key=lambda name: len(lean[name].splitlines()))
        if any(len(data.splitlines()) > 10_000 for data in lean.values()):
            raise ValueError(f"Lean source line cap: {paper}")
        challenge = contents["Challenge.lean"]
        if len(challenge.splitlines()) > 1000 or len(challenge) > 100 * 1024:
            raise ValueError(f"Palomar Challenge cap: {paper}")
        manuscript_assets = [name for name in members if Path(name).suffix.lower()
                             in {".tex", ".bib", ".bbl", ".pdf", ".png", ".jpg"}]
        if manuscript_assets:
            raise ValueError(f"manuscript assets in proof candidate: {paper}")
        candidates[paper] = {
            "zip_path": path.relative_to(ROOT).as_posix(),
            "zip_sha256": sha(path.read_bytes()),
            "zip_bytes": path.stat().st_size,
            "members": len(members),
            "lean_files": len(lean),
            "largest_lean_file": largest,
            "largest_lean_lines": len(lean[largest].splitlines()),
            "challenge_lines": len(challenge.splitlines()),
            "challenge_bytes": len(challenge),
            "source_manifest_sha256": sha(contents["source-manifest.json"]),
            "unpacked_bytes": sum(map(len, contents.values())),
            "manuscript_assets": 0,
        }
    return {
        "status": "prepared_local_only",
        "source_commit": revision,
        "toolchain": "leanprover/lean4:v4.35.0-rc3",
        "candidates": candidates,
        "rebuild_command": f"python bfs/formal/palomar/package.py tmp/bfs-palomar-current-210 --revision {revision}",
        "check": "ZIP round trip, exact source manifest, Lean/module/Challenge caps and manuscript exclusion",
        "limitations": "Local proof-only snapshots; public pins and protected LexBFS checker disposition remain open"
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    encoded = json.dumps(render(), indent=2) + "\n"
    if args.check:
        if OUT.read_text(encoding="utf-8") != encoded:
            raise SystemExit("source-only candidate receipt is stale")
    else:
        OUT.write_text(encoded, encoding="utf-8", newline="\n")
    print("source-only Palomar candidates: checked")


if __name__ == "__main__":
    main()
