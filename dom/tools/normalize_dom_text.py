"""Normalize line endings in the dominator-paper research artifacts.

The paper and artifact manifest are historically CRLF files; the research
log and probe are LF files.  Keeping that convention prevents small patches
from turning into whole-file diffs.  A previous patch also exposed a common
failure mode: an unescaped ``\\rho`` in a generated patch can become a raw
carriage return followed by ``ho``.  Repair that byte pattern before the
ordinary line-ending pass.
"""

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))

from pathlib import Path


from dom_verification_layout import repository_root
ROOT = repository_root()
TARGETS = {
    ROOT / "dom_paper" / "dynamicdominators.tex": b"\r\n",
    ROOT / "dom" / "make_dom_artifact.py": b"\r\n",
    ROOT / "dom" / "RESEARCH_LOG_dom.md": b"\n",
    ROOT / "dom" / "lnf_probe_lazy_parking.py": b"\n",
}


def normalize(path, ending):
  data = path.read_bytes()
  # Raw CR + "ho" is the byte-level signature of an accidentally decoded
  # LaTeX/Markdown ``\\rho`` command, not a legitimate line ending.
  data = data.replace(bytes((13,)) + b"ho", b"\\rho")
  data = data.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
  if ending == b"\r\n":
    data = data.replace(b"\n", b"\r\n")
  path.write_bytes(data)


if __name__ == "__main__":
  for target, line_ending in TARGETS.items():
    normalize(target, line_ending)
    print(target.relative_to(ROOT))
