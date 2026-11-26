"""Run the interactive Codex and checkpoint controller in one memory cgroup."""
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--job", required=True)
parser.add_argument("--resume", help="Resume this exact LNF session, never an unrelated last session")
parser.add_argument("--expected-codex-version", help=argparse.SUPPRESS)
parser.add_argument("--update-cli", action="store_true", help="Update the installed CLI inside the same resource cap, without starting a proof turn")
args = parser.parse_args()
job = Path(args.job).resolve()
sys.path.insert(0, str(job / "control"))
from remote_memory import validate
group, limits = validate()
os.sched_setaffinity(0, set(sorted(os.sched_getaffinity(0))[:4]))
env = dict(os.environ)
env.update(LEAN_NUM_THREADS="1", TOKIO_WORKER_THREADS="1", RAYON_NUM_THREADS="2",
           OPENBLAS_NUM_THREADS="4", OMP_NUM_THREADS="4", MKL_NUM_THREADS="4", NUMEXPR_NUM_THREADS="4",
           ELAN_HOME=str(job / "elan"))
env["PATH"] = str(job / "toolchain/lean-4.35.0-rc3-linux/bin") + ":/home/morse/.local/bin:/usr/bin:/bin"
binary = Path("/home/morse/.local/bin/codex")
probe = subprocess.run([str(binary), "--version"], env=env, capture_output=True,
                       text=True, timeout=15, check=True)
version = probe.stdout.strip()
if args.update_cli:
    result = subprocess.call([str(binary), "--no-daemon", "update"], cwd=job / "repo", env=env)
    updated = subprocess.run([str(binary), "--version"], env=env, capture_output=True,
                             text=True, timeout=15, check=True)
    (job / "control/cli_update.json").write_text(json.dumps({
        "before": version, "after": updated.stdout.strip(), "exit_code": result,
        "updated_at_utc": datetime.now(timezone.utc).isoformat(),
        "enforced_limits": limits, "proof_session_started": False}, indent=2) + "\n")
    raise SystemExit(result)
executable = {"version": version, "resolved_executable": str(binary.resolve()),
              "observed_at_utc": datetime.now(timezone.utc).isoformat(),
              "cgroup": str(group), "enforced_limits": limits,
              "strict_cli_version_pin": False,
              "legacy_requested_codex_version": args.expected_codex_version}
(job / "control/codex_executable.json").write_text(json.dumps(executable, indent=2) + "\n")
with (job / "control/controller.log").open("a", encoding="utf-8") as log:
    worker = subprocess.Popen([sys.executable, str(job / "control/controller.py"), "--job", str(job)],
                              env=env, stdout=log, stderr=subprocess.STDOUT)
    command = ["/home/morse/.local/bin/codex", "--no-daemon", "--no-alt-screen", "--model", "gpt-6.1-sol", "--enable", "goals", "--enable", "code_mode_host",
               "--disable", "multi_agent", "--disable", "fast_mode", "--disable", "memories",
               "--config", 'model_reasoning_effort="medium"',
               "--config", 'service_tier="default"',
               "--config", 'memories.generate_memories=false',
               "--config", 'memories.use_memories=false',
               "--config", 'model_auto_compact_token_limit=120000',
               "--config", 'tool_output_token_limit=3000',
               "--config", 'model_verbosity="low"',
               "--config", 'model_reasoning_summary="none"',
               "--ask-for-approval", "never", "--sandbox", "workspace-write",
               "--search", "--cd", str(job / "repo"),
               "--config", "projects." + json.dumps(str(job / "repo")) + '.trust_level="trusted"']
    session_id = args.resume
    recorded = job / "control/session.json"
    if not session_id and recorded.exists():
        session_id = json.loads(recorded.read_text()).get("session_id")
    fallback = job / "control/request.json"
    if not session_id and fallback.exists():
        session_id = json.loads(fallback.read_text()).get("session_id")
    if session_id:
        import uuid
        session_id = str(uuid.UUID(session_id))
        command.extend(["resume", session_id])
    (job / "control/launch.json").write_text(json.dumps({"command": command, "enforced_limits": limits,
                   "codex_executable": executable,
                   "controller_pid": worker.pid, "shared_daemon_disabled": True}, indent=2) + "\n")
    try:
        result = subprocess.call(command, cwd=job / "repo", env=env)
    finally:
        worker.terminate()
        try:
            worker.wait(timeout=30)
        except subprocess.TimeoutExpired:
            worker.kill()
            worker.wait()
raise SystemExit(result)
