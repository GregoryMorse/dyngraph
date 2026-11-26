"""Install the exact official Linux Lean release inside the remote job folder.

Requires the remote cgroup cap. Stream downloads to disk, verify GitHub's
asset SHA-256 digest and the compiler's exact release/commit. No global elan
or user toolchain changes. The input repository is already staged separately.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import subprocess
import urllib.request
from remote_memory import validate, write

VERSION = "4.35.0-rc3"
COMMIT = "470d5ce1400764999581fd26d5d72b00d990b0f4"


def main():
    _, limits = validate()
    root = Path.cwd()
    status = root / "prepare_status.json"
    state = {"state": "release_metadata", "enforced_limits": limits}
    write(status, state)
    request = urllib.request.Request(
        "https://api.github.com/repos/leanprover/lean4/releases/tags/v" + VERSION,
        headers={"User-Agent": "LNF-Formalization"})
    with urllib.request.urlopen(request, timeout=60) as response:
        release = json.load(response)
    asset = next(a for a in release["assets"] if a["name"] == "lean-" + VERSION + "-linux.tar.zst")
    if not asset.get("digest", "").startswith("sha256:"):
        raise RuntimeError("Official release asset lacks a SHA-256 digest.")
    archive = root / asset["name"]
    state.update(state="downloading", asset_url=asset["browser_download_url"], expected_digest=asset["digest"], expected_size=asset["size"], downloaded=0)
    write(status, state)
    sha = hashlib.sha256()
    with urllib.request.urlopen(asset["browser_download_url"], timeout=60) as response, archive.open("wb") as output:
        while chunk := response.read(1024 * 1024):
            output.write(chunk)
            sha.update(chunk)
            state["downloaded"] += len(chunk)
            if state["downloaded"] % (16 * 1024 * 1024) == 0:
                write(status, state)
    if state["downloaded"] != asset["size"] or "sha256:" + sha.hexdigest() != asset["digest"]:
        raise RuntimeError("Lean release archive digest/size mismatch.")
    state.update(state="extracting", downloaded_sha256=sha.hexdigest())
    write(status, state)
    toolchains = root / "toolchain"
    toolchains.mkdir(exist_ok=True)
    subprocess.run(["tar", "--use-compress-program=zstd", "-xf", str(archive), "-C", str(toolchains)], check=True)
    binary = toolchains / ("lean-" + VERSION + "-linux") / "bin/lean"
    version = subprocess.run([str(binary), "--version"], capture_output=True, text=True, check=True).stdout.strip()
    if VERSION not in version or COMMIT not in version:
        raise RuntimeError("Unexpected compiler version: " + version)
    state.update(state="ready", version=version, compiler_commit=COMMIT, bin_dir=str(binary.parent))
    write(status, state)
    print(json.dumps(state), flush=True)


if __name__ == "__main__":
    main()
