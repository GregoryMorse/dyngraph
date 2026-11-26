"""Request an audit without sending a message that interrupts the Codex Goal."""
from datetime import datetime, timezone
import argparse
from pathlib import Path
import json
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--job", help="For the user/controller, outside the agent sandbox")
parser.add_argument("--reason", default="user requested latest checkpoint")
parser.add_argument("--wait", action="store_true")
args = parser.parse_args()
path = Path(args.job) / "control/request.json" if args.job else Path.cwd() / ".lnf-grind/request.json"
path.parent.mkdir(parents=True, exist_ok=True)
stamp = datetime.now(timezone.utc).isoformat()
temp = path.with_suffix(".tmp")
temp.write_text(json.dumps({"requested_at_utc": stamp, "reason": args.reason}) + "\n")
temp.replace(path)
print(stamp, flush=True)
if args.wait:
    status = Path(args.job) / "control/status.json" if args.job else Path.cwd() / ".lnf-grind/result.json"
    while True:
        if status.exists():
            value = json.loads(status.read_text())
            if args.job:
                done = value.get("requested_at_utc", "") >= stamp and value.get("state") in {"idle", "audit_failed"}
            else:
                done = status.stat().st_mtime >= path.stat().st_mtime
            if done:
                print(json.dumps(value), flush=True)
                raise SystemExit(0 if value.get("ok", value.get("state") == "idle") else 1)
        time.sleep(5)
