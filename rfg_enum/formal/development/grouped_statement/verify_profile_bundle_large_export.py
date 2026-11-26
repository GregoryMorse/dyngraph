"""Serial 512-MiB export profile, with the unchanged actual data-hole audit."""
from pathlib import Path
import argparse
import re
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('prefixes', nargs='+')
args = parser.parse_args()
root = Path(__file__).resolve().parent
for prefix in args.prefixes:
    assert re.fullmatch('[a-z][a-z0-9-]+', prefix)
    subprocess.run([sys.executable, str(root/'verify_independent_interface_large_export.py'),
        '--plan', str(root/(prefix+'-plan.json'))], check=True, timeout=1200)
    subprocess.run([sys.executable, str(root/'verify_challenge_audit.py'),
        '--prefix', prefix], check=True, timeout=420)
    print('EXACT PROFILE VERIFIED (512 MiB export cap):', prefix, flush=True)
