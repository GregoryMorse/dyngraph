"""Fetch immutable LNF checkpoints into isolated local checkouts, never the active tree.

On Windows run through tools/memory_exec.py. SSH/SCP and Git are sequential;
Git receives a local bundle so no nested SSH process escapes the process budget.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import time

HOST = "157.181.172.78"
JOB = "/home/morse/codex-lnf-formal-20261006-source-repair-trace"
FORMAL = Path(__file__).resolve().parent.parent


def run(command):
    # This watcher runs under pythonw with no console. Every child needs its own
    # flag: CREATE_NO_WINDOW is not inherited by SSH/SCP/Git subprocesses.
    creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    result = subprocess.run(command, capture_output=True, text=True, check=True,
                            creationflags=creationflags)
    return result.stdout.strip()


def ssh(*args):
    return run(["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                "-o", "ForwardAgent=no", "-o", "ConnectTimeout=12", HOST, *args])


def scp(remote, local):
    run(["scp", "-q", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
         "-o", "ForwardAgent=no", HOST + ":" + remote, str(local)])


def digest(path):
    sha = hashlib.sha256()
    with path.open("rb") as file:
        while block := file.read(1024 * 1024):
            sha.update(block)
    return sha.hexdigest()


def safe_name(name):
    assert re.fullmatch(r"[A-Za-z0-9._-]+", name), name
    return name


def unpack(artifact, destination):
    destination.mkdir(parents=True, exist_ok=True)
    with tarfile.open(artifact, "r:gz") as archive:
        for member in archive:
            parts = PurePosixPath(member.name)
            assert not parts.is_absolute() and ".." not in parts.parts
            target = destination.joinpath(*parts.parts).resolve()
            assert target.is_relative_to(destination.resolve())
            if member.isdir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                assert member.isfile(), "Links/devices are forbidden in checkpoint artifacts"
                target.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as source, target.open("wb") as output:
                    shutil.copyfileobj(source, output, 1024 * 1024)


def git(repo, *args):
    return run(["git", "-C", str(repo), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", action="store_true", help="Fetch latest WIP, which may fail its audit")
    parser.add_argument("--fresh", action="store_true", help="Request a new checkpoint without messaging/pausing Codex")
    parser.add_argument("--status", action="store_true")
    parser.add_argument("--extract-artifacts", action="store_true", help="Also unpack all retained compiler artifacts")
    parser.add_argument("--wait-seconds", type=int, default=1800)
    args = parser.parse_args()
    if args.status:
        print(ssh("cat", JOB + "/control/status.json"))
        return
    if args.fresh:
        requested = ssh("/usr/bin/python3", JOB + "/control/request_checkpoint.py", "--job", JOB,
                        "--reason", "local-pull-request")
        stamp = requested.splitlines()[0].strip()
        print(requested, flush=True)
        deadline = time.monotonic() + args.wait_seconds
        while time.monotonic() < deadline:
            state = json.loads(ssh("cat", JOB + "/control/status.json"))
            if state.get("requested_at_utc", "") >= stamp and state.get("state") in {"idle", "audit_failed"}:
                if state["state"] == "audit_failed" and not args.snapshot:
                    raise RuntimeError(state.get("last_error", "Audit failed; previous verified export retained"))
                break
            time.sleep(10)
        else:
            raise TimeoutError("Fresh checkpoint is still pending; prior verified export is safe")
    pointer = "latest_snapshot.json" if args.snapshot else "latest.json"
    metadata = json.loads(ssh("cat", JOB + "/exports/" + pointer))
    name = safe_name(metadata["checkpoint"])
    destination = FORMAL / ".lake/server_grind/checkpoints" / name
    receipt = destination / "FETCHED.json"
    destination.mkdir(parents=True, exist_ok=True)
    (destination / "checkpoint.json").write_text(json.dumps(metadata, indent=2) + "\n")
    baseline_file = destination / "baseline.json"
    scp(JOB + "/control/baseline.json", baseline_file)
    baseline = json.loads(baseline_file.read_text())
    for key in ["bundle"] + (["artifacts"] if metadata["verified"] else []):
        filename = safe_name(metadata[key])
        path = destination / filename
        if not path.exists() or digest(path) != metadata[key + "_sha256"]:
            scp(JOB + "/exports/" + filename, path)
        assert digest(path) == metadata[key + "_sha256"], filename
        assert path.stat().st_size == metadata[key + "_bytes"]
    repo = destination / "repo"
    branch = "lnf-verified" if metadata["verified"] else "lnf-snapshot"
    if not (repo / ".git").exists():
        run(["git", "-c", "pack.threads=2", "-c", "index.threads=2", "-c", "core.packedGitWindowSize=16m",
             "-c", "core.packedGitLimit=128m", "clone", "--branch", branch,
             str(destination / metadata["bundle"]), str(repo)])
    assert git(repo, "rev-parse", "HEAD") == metadata["commit"]
    assert git(repo, "rev-parse", "lnf-baseline") == metadata["baseline_commit"] == baseline["baseline_commit"]
    if metadata["verified"]:
        artifacts = destination / "artifacts"
        if args.extract_artifacts:
            unpack(destination / metadata["artifacts"], artifacts)
        else:
            output = artifacts / "lnf/formal/verification_report.json"
            output.parent.mkdir(parents=True, exist_ok=True)
            with tarfile.open(destination / metadata["artifacts"], "r:gz") as archive:
                member = archive.getmember("lnf/formal/verification_report.json")
                assert member.isfile() and member.size < 8_000_000
                with archive.extractfile(member) as source, output.open("wb") as target:
                    shutil.copyfileobj(source, target, 1024 * 1024)
        report_path = repo / "lnf/formal/verification_report.json"
        report = json.loads(report_path.read_text())
        assert digest(report_path) == digest(artifacts / "lnf/formal/verification_report.json")
        assert "4.35.0-rc3" in report["toolchain"]
        for relative, sha in report["source_sha256"].items():
            assert digest(repo / relative) == sha, relative
        assert digest(repo / "lnf/formal/claims.json") == report["claims_sha256"]
        for relative, sha in baseline["frozen_sha256"].items():
            assert digest(repo / relative) == sha, relative
        for root, axioms in baseline["audited_roots"].items():
            assert report["audited_roots"][root] == axioms, root
        assert len(report["source_sha256"]) == metadata["sources"]
        assert len(report["audited_roots"]) == metadata["audited_roots"]
        assert report["paper_fully_verified"] == metadata["paper_fully_verified"]
    value = {"checkpoint": name, "commit": metadata["commit"], "verified": metadata["verified"],
             "fetched_at_utc": datetime.now(timezone.utc).isoformat(), "checkout": str(repo),
             "hashes_checked": True, "active_workspace_untouched": True,
             "paper_fully_verified": metadata.get("paper_fully_verified")}
    receipt.write_text(json.dumps(value, indent=2) + "\n")
    latest = FORMAL / ".lake/server_grind" / ("latest_snapshot_local.json" if args.snapshot else "latest_local.json")
    temp = latest.with_suffix(".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(latest)
    print(json.dumps(value, indent=2))


if __name__ == "__main__":
    main()
