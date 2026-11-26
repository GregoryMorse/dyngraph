"""The region-decomposition recurrence system: labeled reducible families (paper Sec. 4).

Curated view over rfg_enum.core (the single source of truth).
"""
from .core import (  # noqa: F401
    count_labeled_reducible_cfgs,
    count_labeled_reducible_single_source,
    count_labeled_reducible_strong,
)

__all__ = ['count_labeled_reducible_cfgs', 'count_labeled_reducible_single_source', 'count_labeled_reducible_strong']
