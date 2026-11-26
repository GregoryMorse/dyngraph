"""Keep Lean project roots stable while verification files have their own home."""
from pathlib import Path
import sys

_FORMAL = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(_FORMAL.parents[1] / 'tools'))
from research_layout import LayoutPath, source_matches_receipt


def formal_root():
    return LayoutPath(_FORMAL)
