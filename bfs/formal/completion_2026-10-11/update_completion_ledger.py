"""Compatibility entry point for the user-scoped mathematical paper ledger.

The previous backend/CPU generator remains in Git and must not regenerate
implementation/compiler/ABI requirements as paper prerequisites.
"""
from pathlib import Path
import runpy
import sys

formal = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(formal))
runpy.run_path(str(formal/'update_paper_ledger.py'), run_name='__main__')
