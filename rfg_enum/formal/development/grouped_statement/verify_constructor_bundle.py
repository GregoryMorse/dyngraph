"""Serial exact comparison and data-hole audit for a constructor-contract plan."""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
prefix = sys.argv[1]
assert re.fullmatch('[a-z][a-z0-9-]+', prefix)
subprocess.run([sys.executable, str(root/'verify_constructor_interface.py'),
    '--plan', str(root/(prefix+'-plan.json'))], check=True, timeout=1200)
subprocess.run([sys.executable, str(root/'verify_challenge_audit.py'),
    '--prefix', prefix], check=True, timeout=420)
print('EXACT CONSTRUCTOR PROFILE VERIFIED:', prefix, flush=True)
