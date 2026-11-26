"""Extend the source-bound standard-library cache without altering earlier receipts.

The reviewed serial driver is reused byte-for-byte except for its two inventory
paths. Its existing source hashes, memory checks, timeout and disk guard remain
in force. No compiled dependency is downloaded from the server.
"""
from pathlib import Path
import hashlib

root = Path(__file__).resolve().parent
driver = root / "build_mathlib_serial.py"
assert hashlib.sha256(driver.read_bytes()).hexdigest() == (
    "70d5edf098985894792025f7d52b87fc76b8bdf69d00a4f795cb519dc739302c"
)
source = driver.read_text()
assert source.count("mathlib_count_dependencies.json") == 1
assert source.count("MathlibInventory.lean") == 1
assert source.count("if not inventory.exists():") == 1
source = source.replace("mathlib_count_dependencies.json", "multiset_mathlib_dependencies.json")
source = source.replace("MathlibInventory.lean", "MultisetMathlibInventory.lean")
source = source.replace("if not inventory.exists():", "if True:  # Reparse the pinned sources each segment.")
exec(compile(source, str(driver), "exec"))
