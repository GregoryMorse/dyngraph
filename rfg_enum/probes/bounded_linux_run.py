"""One monitored research child with hard address-space and total-memory caps.

Linux only. This does not stop or alter any unrelated process. The child
has its own process group, and only that group is terminated by the guard.
"""
import argparse
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time


def used_memory():
    fields = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        key, value = line.split(":", 1)
        fields[key] = int(value.split()[0]) * 1024
    return fields["MemTotal"] - fields["MemAvailable"]


def rss(pid):
    try:
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith("VmRSS:"):
                return int(line.split()[1]) * 1024
    except FileNotFoundError:
        pass
    return 0


def stop(child):
    if child.poll() is not None:
        return
    try:
        os.killpg(child.pid, signal.SIGTERM)
    except ProcessLookupError:
        child.wait()
        return
    try:
        child.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        child.wait()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--memory-gib", type=float, required=True)
    parser.add_argument("--total-cap-gib", type=float, required=True)
    parser.add_argument("--seconds", type=int, required=True)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    if not args.command or min(args.memory_gib, args.total_cap_gib, args.seconds) <= 0:
        parser.error("positive caps and a command are required")
    limit = int(args.memory_gib * (1 << 30))
    total_cap = int(args.total_cap_gib * (1 << 30))
    initial = used_memory()
    if initial + limit >= total_cap:
        raise RuntimeError(("insufficient total-memory headroom", initial, limit, total_cap))

    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        resource.setrlimit(resource.RLIMIT_CPU, (args.seconds, args.seconds))
        resource.setrlimit(resource.RLIMIT_FSIZE, (16 << 20, 16 << 20))

    started = time.monotonic()
    child = subprocess.Popen(args.command, preexec_fn=limits, start_new_session=True)
    print("CHILD", child.pid, "AS_CAP_BYTES", limit,
          "INITIAL_TOTAL_USED", initial, "TOTAL_CAP_BYTES", total_cap, flush=True)
    peak_rss = peak_total = 0
    try:
        while child.poll() is None:
            current = used_memory()
            peak_total = max(peak_total, current)
            peak_rss = max(peak_rss, rss(child.pid))
            # Leave one full child-size margin below the hard overall cap.
            if current >= total_cap - limit:
                print("STOP_TOTAL_MEMORY", current, flush=True)
                stop(child)
                return 125
            if time.monotonic() - started >= args.seconds:
                print("STOP_TIMEOUT", args.seconds, flush=True)
                stop(child)
                return 124
            time.sleep(1)
        print("EXIT", child.returncode, "SECONDS", round(time.monotonic() - started, 3),
              "PEAK_CHILD_RSS", peak_rss, "PEAK_TOTAL_USED", peak_total, flush=True)
        return child.returncode
    finally:
        stop(child)


if __name__ == "__main__":
    sys.exit(main())
