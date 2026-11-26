"""T1/T2 and dominator-characterization reducibility oracles (paper Sec. 2).

Curated view over rfg_enum.core (the single source of truth).
"""
from .core import (  # noqa: F401
    is_reducible,
    is_reducible_general,
)

__all__ = ['is_reducible', 'is_reducible_general']
