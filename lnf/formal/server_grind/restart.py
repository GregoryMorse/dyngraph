"""Compatibility entry point: recover via the safe manager without killing a live pane."""
import os
from pathlib import Path

job = Path('/home/morse/codex-lnf-formal-20261006-source-repair-trace')
os.execv('/usr/bin/python3', ['/usr/bin/python3', str(job / 'control/session.py'),
                           '--job', str(job), '--no-attach'])
