"""Run the ordinary BFS verifier inside its capped Linux systemd service."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

import check


def require_server_guard():
    if sys.platform != "linux":
        raise RuntimeError("Use the guarded local verifier outside Linux")
    root = Path.home().resolve()
    if check.ROOT.parent != root or not re.fullmatch(r"codex-bfs-ordinary-[a-z0-9-]+", check.ROOT.name):
        raise RuntimeError("Run in an isolated ordinary BFS audit directory")
    unit = check.ROOT.name + ".service"
    properties = dict(line.split("=", 1) for line in subprocess.check_output(
        ["systemctl", "--user", "show", unit, "--property=MainPID", "--property=MemoryMax",
         "--property=MemorySwapMax", "--property=TasksMax"], text=True).splitlines())
    group, = (line[3:] for line in Path("/proc/self/cgroup").read_text().splitlines() if line.startswith("0::"))
    cgroup = Path("/sys/fs/cgroup") / group.lstrip("/")
    memory = int((cgroup / "memory.max").read_text())
    swap = int((cgroup / "memory.swap.max").read_text())
    tasks = int((cgroup / "pids.max").read_text())
    if (cgroup.name != unit or properties["MainPID"] != str(os.getpid())
            or not 0 < memory <= 8_000_000_000 or int(properties["MemoryMax"]) != memory
            or swap != 0 or properties["MemorySwapMax"] != "0"
            or not 0 < tasks <= 64 or int(properties["TasksMax"]) != tasks):
        raise RuntimeError("The required enforced service limits are absent")
    active = subprocess.check_output(["systemctl", "--user", "list-units", "--type=service",
        "--state=running", "--no-legend", "--plain"], text=True)
    bfs = [line.split()[0] for line in active.splitlines() if line.strip().startswith("codex-bfs-")]
    if bfs != [unit]:
        raise RuntimeError(f"Overlapping BFS audit services: {bfs}")
    return cgroup, memory, swap, tasks


def main():
    cgroup, memory, swap, tasks = require_server_guard()
    status = 1
    try:
        check.main(require_guard=require_server_guard)
        status = 0
    finally:
        output = Path(sys.argv[1]).resolve()
        if output.is_relative_to(check.ROOT / "tmp") and output.is_dir():
            (output / "resource_stats.json").write_text(json.dumps(dict(
                raw_exit_code=status, memory_limit_bytes=memory, swap_limit_bytes=swap, tasks_limit=tasks,
                peak_cgroup_memory_bytes=int((cgroup / "memory.peak").read_text()),
                enforced_service_limits_verified=True), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
