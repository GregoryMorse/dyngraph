"""Open/recover this exact tmux session; preserve explicit native Goal pauses."""
from __future__ import annotations
import argparse
import fcntl
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

UNIT = 'lnf-grind-20261006.scope'
TARGET = 'lnf:agent'


def command(args, check=True):
    return subprocess.run(args, check=check, capture_output=True, text=True)


def action_for(exists, dead, inside_recovery, scope_active):
    if inside_recovery:
        return 'already_running' if scope_active else 'run_here'
    if exists:
        if dead:
            return 'orphan_scope' if scope_active else 'respawn'
        return 'attach'
    return 'orphan_scope' if scope_active else 'create'


def scoped_launcher(job, update=False):
    args = ['systemd-run', '--user', '--scope', '--unit=lnf-grind-20261006',
            '-p', 'MemoryMax=7500000000', '-p', 'MemorySwapMax=0', '-p', 'TasksMax=64',
            '/usr/bin/python3', str(job / 'control/launcher.py'), '--job', str(job)]
    if update:
        args.append('--update-cli')
    return args


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['open', 'status', 'update'], nargs='?', default='open')
    parser.add_argument('--job', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--no-attach', action='store_true')
    args = parser.parse_args()
    job = args.job.resolve()
    session = json.loads((job / 'control/session.json').read_text())
    import uuid
    session_id = str(uuid.UUID(session['session_id']))
    console = job / 'control/console.sh'
    assert console.is_file() and (job / 'repo').is_dir()
    with (job / 'control/session-management.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        exists = command(['tmux', 'has-session', '-t', '=lnf'], check=False).returncode == 0
        pane = None
        if exists:
            windows = command(['tmux', 'list-windows', '-t', 'lnf', '-F', '#{window_name}']).stdout.splitlines()
            if windows != ['agent']:
                raise SystemExit('Unexpected LNF windows; no pane or session was replaced.')
            panes = command(['tmux', 'list-panes', '-t', TARGET, '-F', '#{pane_id} #{pane_dead}']).stdout.splitlines()
            if len(panes) != 1:
                raise SystemExit('Unexpected LNF panes; no pane or session was replaced.')
            pane_id, dead = panes[0].split()
            pane = (pane_id, dead == '1')
        scope_active = command(['systemctl', '--user', 'is-active', UNIT], check=False).stdout.strip() in {
            'active', 'activating', 'deactivating'}
        inside_recovery = bool(pane and os.environ.get('LNF_RECOVERY_SHELL') == '1'
                               and os.environ.get('TMUX_PANE') == pane[0])
        if args.action == 'status':
            print(json.dumps({'session': 'lnf', 'exists': exists, 'pane': pane,
                              'scope_active': scope_active, 'codex_session_id': session_id,
                              'installed_binary': str(Path('/home/morse/.local/bin/codex').resolve())}, indent=2))
            return
        if args.action == 'update':
            if scope_active:
                raise SystemExit('Exit Codex with /exit first, then run lnf update in its recovery shell.')
            command(['systemctl', '--user', 'reset-failed', UNIT], check=False)
            # This starts only the CLI updater, never a proof/model turn.
            result = subprocess.call(scoped_launcher(job, update=True))
            raise SystemExit(result)
        selected = action_for(exists, bool(pane and pane[1]), inside_recovery, scope_active)
        if selected == 'orphan_scope':
            raise SystemExit('An owned LNF scope is still active without a live pane; inspect lnf status before replacing it.')
        if selected == 'already_running':
            print('Codex is already running in the LNF scope.')
            return
        if selected == 'create':
            command(['tmux', 'new-session', '-d', '-s', 'lnf', '-n', 'agent', '-x', '160', '-y', '48',
                     '-c', str(job / 'repo'), shlex.join(['/bin/bash', str(console)])])
        elif selected == 'respawn':
            command(['tmux', 'respawn-pane', '-t', TARGET, '-c', str(job / 'repo'),
                     shlex.join(['/bin/bash', str(console)])])
        command(['tmux', 'set-window-option', '-t', TARGET, 'remain-on-exit', 'on'])
        # Release before an interactive process; session-management is not a proof lock.
        fcntl.flock(lock, fcntl.LOCK_UN)
        if selected == 'run_here':
            os.execv('/bin/bash', ['/bin/bash', str(console)])
        if args.no_attach:
            print(json.dumps({'session': 'lnf', 'action': selected, 'codex_session_id': session_id,
                              'goal_resume_sent': False, 'cli_version_pinned': False}))
            return
        if os.environ.get('TMUX'):
            os.execvp('tmux', ['tmux', 'switch-client', '-t', '=lnf'])
        os.execvp('tmux', ['tmux', 'attach-session', '-t', '=lnf'])


if __name__ == '__main__':
    main()
