"""Restore checksum-pinned published ZIPs for the optional code/data replays."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
DIRECTORY = ROOT / "artifacts"
MANIFEST = DIRECTORY / "pinned-downloads.json"


def check(path, record):
    if not path.is_file() or path.is_symlink() or path.stat().st_size != record["bytes"]:
        raise ValueError(f"Wrong size or type: {path}")
    with path.open("rb") as handle:
        if hashlib.file_digest(handle, "sha256").hexdigest() != record["sha256"]:
            raise ValueError(f"Wrong SHA-256: {path}")


def ensure_archive(revision, filename, record, offline):
    path = DIRECTORY / filename
    if path.exists() or path.is_symlink() or offline:
        check(path, record)
        return
    url = ("https://raw.githubusercontent.com/GregoryMorse/dyngraph/"
           f"{revision}/artifacts/{filename}")
    fd, temporary = tempfile.mkstemp(prefix=".artifact-download-", dir=DIRECTORY)
    temporary = Path(temporary)
    try:
        count = 0
        with os.fdopen(fd, "wb") as stream, urlopen(url, timeout=60) as payload:
            while block := payload.read(1024 * 1024):
                count += len(block)
                if count > record["bytes"]:
                    raise ValueError(f"Artifact exceeds committed size: {filename}")
                stream.write(block)
        check(temporary, record)
        try:
            os.link(temporary, path)  # Never replace an existing local archive.
        except FileExistsError:
            check(path, record)
    finally:
        temporary.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*", help="select archive basenames; default is all")
    parser.add_argument("--offline", action="store_true", help="verify existing archives only")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    for name in args.names or sorted(manifest["archives"]):
        if name not in manifest["archives"] or name != Path(name).name:
            parser.error(f"Unknown archive: {name}")
        ensure_archive(manifest["source_commit"], name, manifest["archives"][name], args.offline)
        print(f"Verified {name}", flush=True)


if __name__ == "__main__":
    main()
