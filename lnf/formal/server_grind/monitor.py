"""Read-only tmux status window; never sends a prompt or interrupts a Goal."""
import json
from pathlib import Path
import sys
import time

job = Path(sys.argv[1])
while True:
    print("\033[2J\033[H", end="")
    print("LNF: Codex agent window 0 / checkpoint window 1")
    print("Memory cap 7.5GB; no swap. Goal: reducible first, then irreducible.")
    for name in ("control/status.json", "exports/latest.json", "exports/latest_snapshot.json"):
        path = job / name
        if path.exists():
            value = json.loads(path.read_text())
            print("\n" + name)
            print(json.dumps({key: value[key] for key in ("state", "updated_at_utc", "memory_current_bytes", "pids_current", "last_error",
                  "checkpoint", "commit", "verified", "sources", "audited_roots", "paper_fully_verified") if key in value}, indent=2))
    print("\nAttach: tmux attach -t lnf\nSwitch windows: Ctrl-b 0 / Ctrl-b 1\nDetach: Ctrl-b d")
    time.sleep(5)
