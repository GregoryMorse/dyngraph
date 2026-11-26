"""Remote cgroup-protected adapter of the preserved sequential verifier.

The original check.py admission, axiom and ledger constraints are unchanged.
Four Lean threads and a 4096 MB compiler allocation limit are subordinate to
the enforced aggregate 7.5 GB cgroup cap. Never use this adapter locally.

Pins re-reviewed 2026-11-14 (closure handoff batch 1, FIXES M17): check.py and audit_layout.py
gained stricter gates only (malformed-selector rejection, single-name claim roots, frozen-witness
exclusion with receipt and root-preservation checks, section-aware theorem coverage with alias
resolution); no earlier constraint was removed. Previous pins: check.py 7b8ef573dc045527,
audit_layout.py 0ac51519668d8f88.

Re-pinned 2026-11-14 (LNF module migration M5): audit_layout.py's audit-part header assertion
now requires the module header (`module`, blank, `import LNF.AuditAliases`, blank, then the
first `#print axioms` line) instead of the legacy `import LNF.AuditAliases` first line; the
receipt hashes, selector count, ordered-selector digest and alias checks are unchanged.
Previous audit_layout.py pin: 75498ddb3b6bb6c8.
"""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parents[1] / 'verify'))
import hashlib
import json
from pathlib import Path
from datetime import datetime, timezone
import sys
from remote_memory import validate, write

from lnf_formal_layout import formal_root, source_matches_receipt
HERE = formal_root()
CHECK_SHA = "8c08e1db4519cd87bd8ceea6ba62efe69a1adad4f4fcbf853ffb65c29680eff4"
SERIAL_SHA = "fcbdb6a00d0914e6c3dd2ad77c914ba74c76e4ab15127d1854000fd49e75a8d6"
AUDIT_LAYOUT_SHA = "a50627fb39fa3377ad54a6f22b1bcac762d6da0b54f072658b37696cc6c855b8"


def main():
    _, limits = validate()
    checker = HERE / "check.py"
    if not source_matches_receipt(checker, CHECK_SHA):
        raise RuntimeError("The preserved original checker hash changed.")
    original = HERE / "tools/verify_serial.py"
    if not source_matches_receipt(original, SERIAL_SHA):
        raise RuntimeError("The preserved sequential verifier hash changed.")
    if not source_matches_receipt(HERE/'audit_layout.py', AUDIT_LAYOUT_SHA):
        raise RuntimeError('The reviewed complete-audit parser/layout hash changed.')
    source = original.read_text(encoding="utf-8")
    edits = [
        ('STATE = HERE / ".lake/lean435_serial"', 'STATE = HERE / ".lake/lean435_remote"'),
        ('str(Path(lake).with_name("lean.exe"))', 'str(Path(lake).with_name("lean"))'),
        ('[lean, "-M", "768", "-j1",', '[lean, "-M", "4096", "-j4",'),
        ('[lean, "-j1", command[-1]]', '[lean, "-M", "4096", "-j4", command[-1]]'),
    ]
    for before, after in edits:
        if source.count(before) != 1:
            raise RuntimeError("Unexpected preserved verifier shape: " + before)
        source = source.replace(before, after)
    namespace = {"__name__": "lnf_remote_serial_adapter", "__file__": str(original)}
    exec(compile(source, str(original) + " [explicit remote adapter]", "exec"), namespace)
    # Replace only the platform resource check; require a real aggregate cap.
    namespace["require_protection"] = validate
    state = HERE / ".lake/lean435_remote"
    state.mkdir(parents=True, exist_ok=True)
    write(state / "adapter.json", {
        "started_at_utc": datetime.now(timezone.utc).isoformat(),
        "original_serial_verifier_sha256": hashlib.sha256(original.read_bytes()).hexdigest(),
        "original_checker_sha256": CHECK_SHA, "explicit_text_edits": edits,
        "audit_layout_sha256": AUDIT_LAYOUT_SHA,
        "resource_check_replacement": "remote_memory.validate: enforced cgroup v2 aggregate limits",
        "enforced_limits": limits, "all_original_checker_constraints_preserved": True,
    })
    namespace["main"]()


if __name__ == "__main__":
    main()
