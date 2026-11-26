"""The somewhere-reducible kernel: moments, cores, towers, trees of towers (paper Sec. 8).

Curated view over rfg_enum.core (the single source of truth).
"""
from .core import (  # noqa: F401
    valid_header_distribution,
    reducible_from_fixed_root_set,
    core_collapse,
    core_inflatable_degrees,
    core_fiber,
    peel_conditions,
    count_labeled_selfcores,
    count_labeled_strong_two_valid,
    count_labeled_flat_strong,
    count_labeled_flat_marked,
    flat_valid_header_distribution,
    count_labeled_flat_p_marked,
    count_labeled_flat_p_marked_closed,
    count_labeled_s_cores,
    count_labeled_strong_s_valid,
    count_labeled_s_core_degrees,
)

__all__ = ['valid_header_distribution', 'reducible_from_fixed_root_set', 'core_collapse', 'core_inflatable_degrees', 'core_fiber', 'peel_conditions', 'count_labeled_selfcores', 'count_labeled_strong_two_valid', 'count_labeled_flat_strong', 'count_labeled_flat_marked', 'flat_valid_header_distribution', 'count_labeled_flat_p_marked', 'count_labeled_flat_p_marked_closed', 'count_labeled_s_cores', 'count_labeled_strong_s_valid', 'count_labeled_s_core_degrees']
