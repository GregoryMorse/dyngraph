"""OEIS proposal metadata, printer, and b-file writer (paper Sec. 10).

Curated view over rfg_enum.core (the single source of truth).
"""
from .core import (  # noqa: F401
    print_oeis_proposals,
    write_oeis_bfiles,
    print_new_sequences,
)

__all__ = ['print_oeis_proposals', 'write_oeis_bfiles', 'print_new_sequences']
