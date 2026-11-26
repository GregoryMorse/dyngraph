"""Dominator research and the separate Dom Lean project.

Historical Python experiments use sibling absolute imports. Keep that
interface available both to script entry points and package consumers.
"""
from pathlib import Path
import sys

_HERE = Path(__file__).resolve().parent
for _path in (_HERE / 'verify', _HERE, _HERE.parent / 'lnf', _HERE.parent):
    if str(_path) not in sys.path:
        sys.path.append(str(_path))
