"""Publish immutable Git checkpoints only after the preserved Lean audit passes.

Run outside the Codex writable workspace, inside the SAME bounded cgroup.
The agent writes .lnf-grind/request.json; a user can also request a snapshot
through control/request.json. Successful snapshots are exported atomically.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time


def digest(path):
    sha = hashlib.sha256()
    with Path(path).open("rb") as file:
        while block := file.read(1024 * 1024):
            sha.update(block)
    return sha.hexdigest()


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    temp.replace(path)


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def git(repo, *args, env=None, binary=False):
    result = subprocess.run(["git", "-C", str(repo), *args], env=env,
                            capture_output=True, text=not binary, check=True)
    return result.stdout if binary else result.stdout.strip()


def allowed(relative):
    path = Path(relative)
    if path.is_absolute() or ".." in path.parts:
        return False
    if relative in {".codex/hooks.json", ".codex/config.toml"}:
        return True
    if any(p.lower() in {".ssh", ".aws", ".codex", ".agents", ".env", ".git"} for p in path.parts):
        return False
    if relative in {".gitignore", "AGENTS.md", "source_manifest.json", "LNF_SERVER_GOAL.md", "dfs.py", "graph.py"}:
        return True
    scope = relative.startswith(("lnf/formal/", "lnf_paper/", "enum_paper/formal/")) or (
        relative.startswith("lnf/lnf_") and path.suffix == ".py")
    return scope and (path.suffix in {".lean", ".py", ".json", ".md", ".tex", ".bib", ".patch", ".sh", ".ps1"}
                      or path.name == "lean-toolchain")


def snapshot(repo, reason):
    names = git(repo, "ls-files", "--cached", "--others", "--exclude-standard", "-z", binary=True).decode("utf-8").split("\0")
    for name in filter(None, names):
        if not allowed(name) or (repo / name).is_symlink():
            raise RuntimeError("Out-of-scope or symbolic-link snapshot path: " + name)
    git(repo, "add", "-A", "--", ".")
    if git(repo, "diff", "--cached", "--name-only"):
        git(repo, "commit", "-m", "LNF work capture: " + reason[:100])
    return git(repo, "rev-parse", "HEAD")


def materialize(repo, commit, dest):
    # Only source files are replaced. Compiler outputs stay in the fixed
    # verification workspace so exact source/dependency cache hits remain useful.
    dest.mkdir(exist_ok=True)
    wanted = set(git(repo, "ls-tree", "-r", "--name-only", commit).splitlines())
    prior = dest / ".lnf-materialized.json"
    if prior.exists():
        for name in set(read(prior)["files"]) - wanted:
            path = (dest / name).resolve()
            assert path.is_relative_to(dest.resolve()) and allowed(name)
            if path.is_file():
                path.unlink()
    process = subprocess.Popen(["git", "-C", str(repo), "archive", commit], stdout=subprocess.PIPE)
    with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
        for member in archive:
            path = (dest / member.name).resolve()
            assert path.is_relative_to(dest.resolve())
            if member.isdir():
                path.mkdir(parents=True, exist_ok=True)
            else:
                assert member.isfile() and allowed(member.name), member.name
                path.parent.mkdir(parents=True, exist_ok=True)
                with archive.extractfile(member) as source, path.open("wb") as output:
                    shutil.copyfileobj(source, output, 1024 * 1024)
    assert process.wait() == 0
    write(prior, {"commit": commit, "files": sorted(wanted)})


def guard_revision(verify, baseline, report=None):
    for relative, sha in baseline["frozen_sha256"].items():
        if digest(verify / relative) != sha:
            raise RuntimeError("Protected verifier/toolchain/dependency changed: " + relative)
    changed = [name for name, sha in baseline["original_inputs_sha256"].items()
               if digest(verify / name) != sha]
    if changed:
        corrections = read(verify / "lnf/formal/CORRECTIONS.json")["revisions"]
        for name in changed:
            matched = [r for r in corrections if r["path"] == name and
                       r["original_sha256"] == baseline["original_inputs_sha256"][name] and
                       r["current_sha256"] == digest(verify / name)]
            if not matched or any(not r.get("reason") or not r.get("claim_ids") or not r.get("proof_roots") for r in matched):
                raise RuntimeError("Original input changed without explicit correction provenance: " + name)
            if report and any(root not in report["audited_roots"] for r in matched for root in r["proof_roots"]):
                raise RuntimeError("Correction lacks audited kernel roots: " + name)
    return changed


def export_wip(job, repo, commit, reason):
    exports = job / "exports"
    exports.mkdir(exist_ok=True)
    pointer = exports / 'latest_snapshot.json'
    if pointer.exists():
        prior = read(pointer)
        bundle = exports / prior['bundle']
        if (prior.get('commit') == commit and bundle.is_file() and
                digest(bundle) == prior['bundle_sha256']):
            prior['capture_reused'] = True
            return prior
    name = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ") + "-wip-" + commit[:12]
    git(repo, "update-ref", "refs/heads/lnf-snapshot", commit)
    bundle = exports / (name + ".bundle")
    git(repo, "bundle", "create", str(bundle), "refs/heads/lnf-snapshot", "refs/tags/lnf-baseline")
    value = {"checkpoint": name, "commit": commit, "verified": False, "reason": reason,
             "bundle": bundle.name, "bundle_sha256": digest(bundle), "bundle_bytes": bundle.stat().st_size,
             "baseline_commit": git(repo, "rev-parse", "lnf-baseline"), "state": "awaiting_audit"}
    write(exports / (name + ".json"), value)
    write(exports / "latest_snapshot.json", value)
    return value


def verified_commit(repo, candidate, report_path):
    index = repo.parent / "control/checkpoint.index"
    if index.exists():
        index.unlink()
    env = dict(os.environ, GIT_INDEX_FILE=str(index))
    git(repo, "read-tree", candidate, env=env)
    blob = git(repo, "hash-object", "-w", str(report_path))
    git(repo, "update-index", "--add", "--cacheinfo", "100644," + blob + ",lnf/formal/verification_report.json", env=env)
    tree = git(repo, "write-tree", env=env)
    commit = git(repo, "commit-tree", tree, "-p", candidate, "-m", "LNF verified checkpoint")
    git(repo, "update-ref", "refs/heads/lnf-verified", commit)
    index.unlink()
    return commit


def export(job, repo, checked, commit, report, changed, log=None):
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    name = stamp + "-" + commit[:12]
    exports = job / "exports"
    exports.mkdir(exist_ok=True)
    bundle = exports / (name + ".bundle")
    git(repo, "bundle", "create", str(bundle), "refs/heads/lnf-verified", "refs/tags/lnf-baseline")
    artifact = exports / (name + ".artifacts.tar.gz")
    with tarfile.open(artifact, "w:gz", compresslevel=1, dereference=True) as archive:
        for relative in ["lnf/formal/verification_report.json", "lnf/formal/.lake/lean435_remote",
                         "lnf/formal/.lake/remote_audit_memory.json", "lnf/formal/.lake/build",
                         "enum_paper/formal/.lake/build"]:
            path = checked / relative
            if path.exists():
                archive.add(path, arcname=relative, recursive=True)
        if log and log.exists():
            archive.add(log, arcname="audit_console.log")
    metadata = {"checkpoint": name, "commit": commit, "checked_at_utc": datetime.now(timezone.utc).isoformat(),
                "verified": True, "toolchain": report["toolchain"], "sources": len(report["source_sha256"]),
                "audited_roots": len(report["audited_roots"]), "paper_fully_verified": report["paper_fully_verified"],
                "counts": report["counts"], "claims_sha256": report["claims_sha256"],
                "bundle": bundle.name, "bundle_sha256": digest(bundle), "bundle_bytes": bundle.stat().st_size,
                "artifacts": artifact.name, "artifacts_sha256": digest(artifact), "artifacts_bytes": artifact.stat().st_size,
                "corrected_original_inputs": changed, "baseline_commit": git(repo, "rev-parse", "lnf-baseline"),
                "source_committed_atomically": True, "full_original_checker_constraints_passed": True}
    write(exports / (name + ".json"), metadata)
    # The pointer advances only after both immutable exports are complete.
    write(exports / "latest.json", metadata)
    return metadata


def checkpoint(job, baseline, reason, request_id=None, snapshot_only=False):
    repo, verify = job / "repo", job / "verify"
    candidate = snapshot(repo, reason)
    wip = export_wip(job, repo, candidate, reason)
    # A Stop hook may return after this immutable turn capture. Verification
    # continues outside the model turn; this acknowledgement is not a proof.
    write(repo / '.lnf-grind/captured.json', {
        'captured_at_utc': datetime.now(timezone.utc).isoformat(),
        'request_id': request_id or {}, 'snapshot': wip,
        'audit_pending': not snapshot_only})
    if snapshot_only:
        return wip
    materialize(repo, candidate, verify)
    changed = guard_revision(verify, baseline)
    formal = verify / "lnf/formal"
    # Kernel evaluation and source tools can write only compiler output directories.
    # The generated report follows a symlink into that writable directory.
    generated = formal / ".lake/generated_reports"
    generated.mkdir(parents=True, exist_ok=True)
    report_path = formal / "verification_report.json"
    report_path.unlink(missing_ok=True)
    report_path.symlink_to(generated / "verification_report.json")
    enum_lake = verify / "enum_paper/formal/.lake"
    enum_lake.mkdir(parents=True, exist_ok=True)
    log = job / "control" / ("audit-" + candidate[:12] + ".log")
    lock_path = repo / ".lnf-grind/verify.lock"
    lock_path.parent.mkdir(exist_ok=True)
    with lock_path.open("a") as lock, log.open("w", encoding="utf-8") as output:
        fcntl.flock(lock, fcntl.LOCK_EX)
        command = ["/usr/bin/bwrap", "--die-with-parent", "--unshare-net", "--ro-bind", "/", "/",
                   "--bind", str(formal / ".lake"), str(formal / ".lake"),
                   "--bind", str(enum_lake), str(enum_lake),
                   "--dev", "/dev", "--proc", "/proc", "--chdir", str(formal),
                   sys.executable, "tools/remote_memory.py", "--stats", ".lake/remote_audit_memory.json",
                   "--", sys.executable, str(job / "control/verify_low_threads.py"), "--formal", str(formal)]
        result = subprocess.run(command, cwd=formal, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"),
                                stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError("Full proof audit failed; latest verified checkpoint remains unchanged. See " + str(log))
    report = read(formal / "verification_report.json")
    for name, sha in report["source_sha256"].items():
        assert digest(verify / name) == sha
    assert digest(formal / "claims.json") == report["claims_sha256"]
    for root, axioms in baseline["audited_roots"].items():
        assert report["audited_roots"][root] == axioms, ("Prior audit root removed or changed", root)
    guard_revision(verify, baseline, report)
    commit = verified_commit(repo, candidate, formal / "verification_report.json")
    metadata = export(job, repo, verify, commit, report, changed, log)
    # Publish the checked report back to the agent only if it still describes
    # exactly the current source/claims state. Never overwrite concurrent work.
    if (all((repo / name).is_file() and digest(repo / name) == sha
            for name, sha in report["source_sha256"].items())
            and digest(repo / "lnf/formal/claims.json") == report["claims_sha256"]):
        write(repo / "lnf/formal/verification_report.json", report)
    wip.update(state="audit_passed", verified_checkpoint=metadata["checkpoint"])
    write(job / "exports/latest_snapshot.json", wip)
    if all(report["paper_fully_verified"].values()):
        result = subprocess.run([sys.executable, str(formal / "inventory.py"), "--check", "--require-complete", "all"], cwd=formal)
        if result.returncode:
            raise RuntimeError("Paper-completion gate did not pass.")
        metadata["completion_gate_passed"] = True
        write(job / "exports/latest.json", metadata)
    return metadata


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--job", required=True)
    parser.add_argument("--interval", type=int, default=900)
    parser.add_argument("--once", action="store_true")
    args = parser.parse_args()
    os.sched_setaffinity(0, set(sorted(os.sched_getaffinity(0))[:4]))
    job = Path(args.job).resolve()
    sys.path.insert(0, str(job / "control"))
    from remote_memory import validate
    group, limits = validate()
    baseline = read(job / "control/baseline.json")
    state_file = job / "control/status.json"
    agent_state = job / "repo/.lnf-grind"
    agent_state.mkdir(exist_ok=True)
    state = {"state": "idle", "enforced_limits": limits, "pid": os.getpid()}
    seen = {str(path): digest(path) for path in [job / "control/request.json", agent_state / "request.json"] if path.is_file()}
    if (job / "exports/latest.json").exists():
        state["latest"] = read(job / "exports/latest.json")
    deadline = time.monotonic() + args.interval
    while True:
        requests = [job / "control/request.json", agent_state / "request.json"]
        periodic = time.monotonic() >= deadline
        requested = args.once or periodic
        explicit = args.once
        reason = "periodic checkpoint"
        for path in requests:
            if path.is_file():
                signature = digest(path)
                if seen.get(str(path)) != signature:
                    seen[str(path)] = signature
                    requested = True
                    explicit = True
                    request = read(path)
                    reason = request.get("reason", "requested checkpoint")
                    if request.get("session_id"):
                        write(job / "control/session.json", {"session_id": request["session_id"], "turn_id": request.get("turn_id"), "source": "trusted Stop event"})
        if requested:
            state.update(state="verifying", requested_at_utc=datetime.now(timezone.utc).isoformat(), reason=reason)
            write(state_file, state)
            try:
                metadata = checkpoint(job, baseline, reason, seen.copy(), snapshot_only=not explicit)
                if explicit:
                    state.update(state="idle", latest=metadata, last_error=None)
                    write(agent_state / "result.json", {"ok": True, "request_id": seen.copy(), "checkpoint": metadata})
                else:
                    state.update(state="idle", latest_wip=metadata, last_error=None)
                    # Periodic capture never claims verification or replaces
                    # the last verified result of a completed agent turn.
            except Exception as error:
                state.update(state="audit_failed", last_error=str(error))
                pointer = job / "exports/latest_snapshot.json"
                if pointer.exists():
                    wip = read(pointer)
                    wip.update(state="audit_failed", audit_error=str(error))
                    write(pointer, wip)
                    write(job / "exports" / (wip["checkpoint"] + ".json"), wip)
                write(agent_state / "result.json", {"ok": False, "error": str(error), "request_id": seen.copy()})
            deadline = time.monotonic() + args.interval
            write(state_file, state)
            if args.once:
                return 0 if state["state"] == "idle" else 1
        state["updated_at_utc"] = datetime.now(timezone.utc).isoformat()
        state["memory_current_bytes"] = int((group / "memory.current").read_text())
        state["pids_current"] = int((group / "pids.current").read_text())
        write(state_file, state)
        time.sleep(2)


if __name__ == "__main__":
    raise SystemExit(main())
