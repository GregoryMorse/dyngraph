"""Operate only the new LNF tmux pane; no unrelated session inspection."""
import argparse
import json
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument("--goal", action="store_true")
parser.add_argument("--capture", action="store_true")
parser.add_argument("--notice", action="store_true")
args = parser.parse_args()
if args.goal:
    text = ("/goal Finish full Lean verification of BOTH LNF papers, reducible first then irreducible, "
            "following LNF_SERVER_GOAL.md and its exact completion gates. Use Lean 4.35.0-rc3, "
            "preserve all prior proofs and the original baseline, make any necessary refuted-claim "
            "corrections explicit with audited kernel roots, and keep substantive proof work going "
            "until both papers pass. The trusted Stop hook checkpoints EVERY turn. Read the contract "
            "and existing ledgers, then continue the named SourceRepairTrace next proof job.")
    subprocess.run(["tmux", "send-keys", "-t", "lnf:agent", "-l", text], check=True)
    subprocess.run(["tmux", "send-keys", "-t", "lnf:agent", "Enter"], check=True)
    print(json.dumps({"native_goal_command_sent": True, "command": text}))
if args.notice:
    text = "Setup verification only: code-mode hosting has now been explicitly RESTORED. You must actually run a workspace command, not infer from prior messages: run `python3 lnf/formal/server_grind/verify.py --target LNF.Reducible.SourceRehangTrace`, then read `.lnf-grind/result.json`. The hash-guarded outer adapter lowers only compiler threading to one and preserves every frozen proof/resource check. Report the observed command result in one sentence and finish this turn for the Stop hook. Do not change sources or complete the Goal; it will be resumed for substantive seed/header proofs after this setup test."
    subprocess.run(["tmux", "send-keys", "-t", "lnf:agent", "-l", text], check=True)
    time.sleep(0.3)
    subprocess.run(["tmux", "send-keys", "-t", "lnf:agent", "Enter"], check=True)
    print("LNF setup notice sent")
if args.capture:
    subprocess.run(["tmux", "capture-pane", "-pt", "lnf:agent", "-S", "-100"], check=True)
