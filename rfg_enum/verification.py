"""The verification harness: the tiered entry point and the
114-check regression suite (paper Sec. 11).

Run as a module (this avoids the double-import RuntimeWarning that
``python -m rfg_enum.core`` provokes, since ``rfg_enum/__init__``
imports ``core`` eagerly):

    python -m rfg_enum.verification quick      # ~1 minute
    python -m rfg_enum.verification standard   # the 114-check suite
    python -m rfg_enum.verification full       # brute one order deeper
    python -m rfg_enum.verification seeded     # provenance + identities

Curated view over rfg_enum.core (the single source of truth).
"""
from .core import (  # noqa: F401
    verify_graph_enum,
    verify_tiers,
)

__all__ = ['verify_graph_enum', 'verify_tiers']

if __name__ == "__main__":
  import sys
  levels = [a for a in sys.argv[1:]
            if a in ("quick", "standard", "full", "seeded")]
  verify_tiers(levels[0] if levels else "standard")
