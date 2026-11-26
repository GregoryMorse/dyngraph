"""Serialize focused agent builds with the external checkpoint audit."""
import fcntl
import os
from pathlib import Path
import subprocess
import sys

formal = Path(__file__).resolve().parent.parent
os.sched_setaffinity(0, set(sorted(os.sched_getaffinity(0))[:4]))
repo = formal.parent.parent
lock = repo / ".lnf-grind/verify.lock"
lock.parent.mkdir(exist_ok=True)
with lock.open("a") as file:
    fcntl.flock(file, fcntl.LOCK_EX)
    raise SystemExit(subprocess.call([sys.executable, str(repo.parent / "control/verify_low_threads.py"), "--formal", str(formal), *sys.argv[1:]], cwd=formal))
