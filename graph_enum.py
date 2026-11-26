"""Compatibility shim: the enumeration library now lives in rfg_enum/.

`import graph_enum` continues to expose the complete module (including
private helpers) by aliasing to rfg_enum.core; running this file directly
preserves the original command-line behavior (verify + proposals, or
`bfiles`).
"""
import sys as _sys
import rfg_enum.core as _core

if __name__ == "__main__":
  if "bfiles" in _sys.argv[1:]:
    _core.write_oeis_bfiles()
  else:
    _core.verify_graph_enum()
    _core.print_new_sequences()
    _core.print_oeis_proposals()
else:
  _sys.modules[__name__] = _core
