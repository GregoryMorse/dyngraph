"""Repository root for relocated dominator experiments and historical receipts."""
from pathlib import Path
import sys

_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(_ROOT / 'tools'))
from research_layout import LayoutPath, source_matches_receipt


def repository_root():
    return LayoutPath(_ROOT)
