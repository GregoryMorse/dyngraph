"""Linux remote jobs: require a real cgroup v2 cap before starting children.

Start with systemd-run --user, MemoryMax=7500000000, MemorySwapMax=0,
TasksMax=64 and CPUQuota=800% where the CPU controller is delegated.
No uncapped or per-process-only memory fallback.
The 0.5 GB reserve stays outside the task cgroup for SSH/launch overhead.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import time

MAX_MEMORY = 7_500_000_000


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def validate():
    if sys.platform != "linux":
        raise RuntimeError("Remote Linux runner only; local Windows caps are unchanged.")
    entries = Path("/proc/self/cgroup").read_text().splitlines()
    unified = [line[3:] for line in entries if line.startswith("0::")]
    if len(unified) != 1:
        raise RuntimeError("A unified cgroup v2 is required.")
    root = Path("/sys/fs/cgroup").resolve()
    group = (root / unified[0].lstrip("/")).resolve()
    if not group.is_relative_to(root) or not group.is_dir():
        raise RuntimeError("Cannot locate own cgroup.")
    values = {key: (group / key).read_text().strip() for key in
              ("memory.max", "memory.swap.max", "pids.max")}
    cpu = group / "cpu.max"
    values["cpu.max"] = cpu.read_text().strip() if cpu.is_file() else "not delegated"
    if values["memory.max"] == "max" or not 0 < int(values["memory.max"]) <= MAX_MEMORY:
        raise RuntimeError("Missing enforced aggregate memory cap below 8 GB.")
    if values["memory.swap.max"] != "0":
        raise RuntimeError("Swap must be disabled for this task cgroup.")
    if values["pids.max"] == "max" or not 0 < int(values["pids.max"]) <= 64:
        raise RuntimeError("Missing process/thread count cap.")
    if cpu.is_file():
        quota, period = values["cpu.max"].split()
        if quota == "max" or not 0 < int(quota) <= 8 * int(period):
            raise RuntimeError("Delegated CPU quota must be at most eight cores.")
    return group, values


def events(group):
    return {key: int(value) for key, value in
            (line.split() for line in (group / "memory.events").read_text().splitlines())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stats", required=True)
    parser.add_argument("--probe", action="store_true")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    group, limits = validate()
    before = events(group)
    state = {"started_at_utc": datetime.now(timezone.utc).isoformat(),
             "cgroup": str(group), "enforced_limits": limits,
             "aggregate_limit_verified": True, "memory_events_before": before,
             "command": args.command, "state": "running", "sampled_peak_bytes": 0}
    if args.probe:
        state["state"] = "probe_passed"
        write(args.stats, state)
        print(json.dumps(state), flush=True)
        return
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        raise RuntimeError("No remote command supplied.")
    os.environ["LEAN_NUM_THREADS"] = "4"
    write(args.stats, state)
    child = subprocess.Popen(command)
    last_write = 0
    while child.poll() is None:
        state["sampled_peak_bytes"] = max(state["sampled_peak_bytes"], int((group / "memory.current").read_text()))
        if time.monotonic() - last_write >= 5:
            state["updated_at_utc"] = datetime.now(timezone.utc).isoformat()
            write(args.stats, state)
            last_write = time.monotonic()
        time.sleep(0.5)
    state.update(state="finished", exit_code=child.returncode,
                 finished_at_utc=datetime.now(timezone.utc).isoformat(), memory_events_after=events(group))
    peak = group / "memory.peak"
    if peak.is_file():
        state["kernel_peak_bytes"] = int(peak.read_text())
    write(args.stats, state)
    sys.exit(child.returncode)


if __name__ == "__main__":
    main()
