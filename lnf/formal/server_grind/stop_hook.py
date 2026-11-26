"""After EVERY turn, await immutable source capture; audit runs outside the turn."""
from datetime import datetime, timezone
import json
import hashlib
from pathlib import Path
import sys
import time

event = json.load(sys.stdin)
job = Path(sys.argv[1]).resolve()
if event.get("session_id"):
    session = job / "control/session.json"
    saved = session.with_suffix(".tmp")
    saved.write_text(json.dumps({"session_id": event["session_id"], "turn_id": event.get("turn_id"), "source": "trusted Stop event"}) + "\n")
    saved.replace(session)
request = job / "control/request.json"
stamp = datetime.now(timezone.utc).isoformat()
temp = request.with_suffix(".tmp")
temp.write_text(json.dumps({"requested_at_utc": stamp, "reason": "agent turn " + event.get("turn_id", "unknown"),
                            "session_id": event.get("session_id"), "turn_id": event.get("turn_id")}) + "\n")
temp.replace(request)
signature = hashlib.sha256(request.read_bytes()).hexdigest()

def budget_message():
    # Passive accounting happens after source capture. It never pauses the Goal
    # or replaces the proof audit; continuation is controlled by the user.
    sys.path.insert(0, str(job / 'control'))
    try:
        from round_budget import after_capture
        return after_capture(job, event)
    except ImportError:
        if (job / 'control/round_budget_policy.json').exists():
            raise
        return ''
deadline = time.monotonic() + 1700
while time.monotonic() < deadline:
    captured = job / 'repo/.lnf-grind/captured.json'
    if captured.exists():
        value = json.loads(captured.read_text())
        if value.get('request_id', {}).get(str(request)) == signature:
            print(json.dumps({'systemMessage':
                'Turn sources saved as immutable checkpoint '+value['snapshot']['commit']+
                '. Controller owns the full audit. Continue proof work; do not poll or rerun the audit. '
                'Only exports/latest.json or .lnf-grind/result.json may establish verified status.' + budget_message()}))
            raise SystemExit(0)
    completed = job / 'repo/.lnf-grind/result.json'
    if completed.exists():
        value = json.loads(completed.read_text())
        if value.get('request_id', {}).get(str(request)) == signature:
            message = ('Turn checkpoint fully audited: '+value['checkpoint']['commit']
                       if value.get('ok') else
                       'Turn checkpoint request failed; previous verified checkpoint retained. '+value.get('error',''))
            print(json.dumps({'systemMessage': message + budget_message()}))
            raise SystemExit(0)
    time.sleep(2)
print(json.dumps({"systemMessage": "Checkpoint capture is still pending. Previous verified checkpoint is safe. Read controller status once; do not label uncaptured work verified."}))
