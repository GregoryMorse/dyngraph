"""Install one isolated Git/Codex/tmux grind, preserving all existing sessions."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from controller import digest, git, read, write, snapshot, export


def prepare(job):
    repo, control = job / "repo", job / "control"
    assert repo.is_dir() and not (repo / ".git").exists(), "Refusing to reinitialize an existing repository"
    control.mkdir(exist_ok=True)
    source = Path(__file__).resolve().parent
    for name in ("controller.py", "launcher.py", "request_checkpoint.py", "stop_hook.py", "monitor.py", "verify_low_threads.py", "efficiency.py"):
        shutil.copyfile(source / name, control / name)
    shutil.copyfile(repo / "lnf/formal/tools/remote_memory.py", control / "remote_memory.py")
    shutil.copyfile(source / "GOAL_PROMPT.md", repo / "LNF_SERVER_GOAL.md")
    (repo / ".gitignore").write_text("**/.lake/\n**/__pycache__/\n*.pyc\n.lnf-grind/\n", encoding="utf-8")
    hooks = repo / ".codex"
    hooks.mkdir(exist_ok=True)
    definition = {"description": "User-authorized LNF checkpoint after each agent turn",
                  "hooks": {"Stop": [{"hooks": [{"type": "command", "command": "/usr/bin/python3 " + str(control / "stop_hook.py") + " " + str(job),
                                                 "timeout": 1800, "statusMessage": "Saving and auditing LNF turn checkpoint"}]}]}}
    write(hooks / "hooks.json", definition)
    report = read(repo / "lnf/formal/verification_report.json")
    for name, sha in report["source_sha256"].items():
        assert digest(repo / name) == sha, ("baseline source mismatch", name)
    assert digest(repo / "lnf/formal/claims.json") == report["claims_sha256"]
    frozen = {"lnf/formal/" + name for name in ("check.py", "inventory.py", "scope.py", "lakefile.lean", "lean-toolchain",
              "tools/verify_serial.py", "tools/verify_remote.py", "tools/remote_memory.py", "tools/memory_exec.py")}
    frozen |= {name for name in report["source_sha256"] if name not in {"lnf/formal/LNF.lean", "lnf/formal/LNF/Audit.lean"}}
    frozen |= {".codex/hooks.json"}
    original = read(repo / "source_manifest.json")["files_sha256"]
    editable = [name for name in original if name.startswith("lnf_paper/") or name in {"dfs.py", "graph.py"}
                or (name.startswith("lnf/lnf_") and name.endswith(".py"))]
    baseline = {"frozen_sha256": {name: digest(repo / name) for name in sorted(frozen)},
                "original_inputs_sha256": {name: digest(repo / name) for name in editable},
                "audited_roots": report["audited_roots"], "hook_sha256": digest(hooks / "hooks.json"),
                "user_authorization": "Run authenticated Codex in tmux lnf; approvals all; checkpoint every agent turn"}
    write(control / "baseline.json", baseline)
    git(repo, "init", "-b", "lnf-work")
    git(repo, "config", "user.name", "LNF checkpoint")
    git(repo, "config", "user.email", "lnf-checkpoint@localhost")
    for key, value in (("pack.threads", "4"), ("index.threads", "4"),
                       ("core.packedGitWindowSize", "16m"), ("core.packedGitLimit", "128m")):
        git(repo, "config", key, value)
    commit = snapshot(repo, "initial checked baseline")
    git(repo, "tag", "lnf-baseline", commit)
    git(repo, "update-ref", "refs/heads/lnf-verified", commit)
    baseline["baseline_commit"] = commit
    write(control / "baseline.json", baseline)
    seed = export(job, repo, repo, commit, report, [])
    write(control / "status.json", {"state": "prepared", "latest": seed})
    # Only nonsensitive top-level preferences are surfaced; auth/config contents remain private.
    config = Path.home() / ".codex/config.toml"
    selected = {}
    if config.exists():
        text = config.read_text()
        for key in ("model", "model_reasoning_effort", "model_provider"):
            found = re.search(r"^" + key + r"\s*=\s*(.+)$", text, re.M)
            if found:
                selected[key] = found.group(1)
    print(json.dumps({"prepared": True, "baseline_commit": commit, "initial_checkpoint": seed,
                      "configured_model_preserved": selected, "hook_sha256": baseline["hook_sha256"]}))


def launch(job):
    if subprocess.run(["tmux", "has-session", "-t", "lnf"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
        raise RuntimeError("tmux lnf already exists; refusing to replace it")
    command = ["systemd-run", "--user", "--scope", "--unit=lnf-grind-20261006", "-p", "MemoryMax=7500000000",
               "-p", "MemorySwapMax=0", "-p", "TasksMax=64", "-p", "CPUQuota=800%", "/usr/bin/python3",
               str(job / "control/launcher.py"), "--job", str(job)]
    import shlex
    subprocess.run(["tmux", "new-session", "-d", "-s", "lnf", "-n", "agent", "-c", str(job / "repo"), shlex.join(command)], check=True)
    subprocess.run(["tmux", "set-option", "-t", "lnf", "history-limit", "20000"], check=True)
    subprocess.run(["tmux", "select-window", "-t", "lnf:agent"], check=True)
    print(json.dumps({"launched": True, "tmux_session": "lnf", "command": command}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--job", required=True)
    parser.add_argument("--prepare", action="store_true")
    parser.add_argument("--launch", action="store_true")
    args = parser.parse_args()
    job = Path(args.job).resolve()
    if args.prepare:
        sys.path.insert(0, str(job))
        from remote_memory import validate
        validate()
        prepare(job)
    if args.launch:
        launch(job)


if __name__ == "__main__":
    main()
