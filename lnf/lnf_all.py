"""Facade re-exporting the full split lnf package under one namespace,
API-compatible with root lnf.py (minus M0/M1 deletions). Use for drop-in
equivalence testing: e.g. LNF_MODULE=lnf_all python ../lnf_audit/fuzz_reachable.py
"""
import os as _os, sys as _sys
_HERE = _os.path.dirname(_os.path.abspath(__file__))
for _p in (_HERE, _os.path.dirname(_HERE)):
  if _p not in _sys.path: _sys.path.insert(0, _p)
del _os, _sys, _HERE, _p
from lnf_common import *
from lnf_red import *
from lnf_irred import *
from lnf_offline import *
from lnf_verify import *
from lnf_views import *
