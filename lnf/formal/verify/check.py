"""Build, admission/axiom audit, and source-to-ledger consistency check."""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from audit_layout import (audit_paths, audit_roots, parse_axiom_audit, theorem_names, alias_targets,
                          is_frozen, frozen_witness_roots, malformed_selectors, valid_root)

from lnf_formal_layout import formal_root
HERE = formal_root()
REPO = HERE.parent.parent
ENUM = REPO / "rfg_enum/formal"
ALLOWED_AXIOMS = {"propext","Classical.choice","Quot.sound"}

def lean_code(text):
    # Lean block comments nest. A line-comment marker inside a block comment
    # is ordinary text (for example Hecht--Ullman followed by the closer).
    outer = re.compile(r"/-|-/|--[^\n]*")
    inner = re.compile(r"/-|-/")
    depth, cursor, result = 0, 0, []
    while True:
        match = (inner if depth else outer).search(text, cursor)
        if match is None:
            tail = text[cursor:]
            result.append("\n" * tail.count("\n") if depth else tail)
            break
        between = text[cursor:match.start()]
        result.append("\n" * between.count("\n") if depth else between)
        word = match.group()
        if word == "/-":
            depth += 1
            result.append(" ")
        elif word == "-/" and depth:
            depth -= 1
            result.append(" ")
        elif word == "-/":
            result.append(word)
        else:
            result.append(" ")
        cursor = match.end()
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(result)

def dependency_sources():
    # The frozen baseline witness (audit_layout.FROZEN_WITNESSES) is historical evidence with its own
    # receipt; it is verified by `frozen_witness_roots`, not compiled into the active closure.
    found, pending = {}, [p for p in HERE.rglob("*.lean") if ".lake" not in p.parts
                          and p.name != "lakefile.lean" and not is_frozen(p)]
    while pending:
        path = pending.pop().resolve()
        if path in found:
            continue
        content = path.read_text(encoding="utf-8-sig")
        found[path] = content
        for line in re.findall(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+)$",lean_code(content),re.M):
            for module in line.split():
                relative = Path(*module.split(".")).with_suffix(".lean")
                resolved = next((p for p in (HERE/relative,ENUM/relative) if p.exists()),None)
                if resolved:
                    pending.append(resolved)
                elif not module.startswith(("Init","Lean","Std")):
                    raise ValueError(f"Unresolved local import: {module}")
    return found

def lake_executable():
    pin = (HERE/"lean-toolchain").read_text(encoding="utf-8-sig").strip()
    elan = Path(os.environ.get("ELAN_HOME",Path.home()/".elan"))
    folder = pin.replace("/","--").replace(":","---")
    exe = elan/"toolchains"/folder/"bin"/("lake.exe" if os.name=="nt" else "lake")
    return str(exe) if exe.exists() else shutil.which("lake") or "lake"

def run(command):
    result = subprocess.run(command,cwd=HERE,capture_output=True,text=True,
                            encoding="utf-8",errors="replace")
    if result.stdout:
        print(result.stdout,end="")
    if result.stderr:
        print(result.stderr,end="",file=sys.stderr)
    if result.returncode:
        raise ValueError(f"Command failed ({result.returncode}): {' '.join(command)}")
    return result.stdout

def main():
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-complete",choices=("reducible","all"))
    args = parser.parse_args()
    sources = dependency_sources()
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b|debug\.skipKernelTC|implemented_by|\bextern\b")
    for path,content in sources.items():
        if forbidden.search(lean_code(content)):
            raise ValueError(f"Unchecked execution construct in {path.relative_to(REPO)}")
    for part in audit_paths():
        bad = malformed_selectors((HERE/part).read_text(encoding="utf-8"))
        if bad:
            raise ValueError(f"Malformed audit selectors in {part}: {bad[:5]}")
    lake = lake_executable()
    run([lake,"build"])
    audit = "".join(run([lake,"env","lean",part]) for part in audit_paths())
    roots = audit_roots()
    observed = parse_axiom_audit(audit, roots, ALLOWED_AXIOMS)
    # Every frozen-witness selector is still an active selector (root-name preservation).
    lost = set(frozen_witness_roots()) - observed.keys()
    if lost:
        raise ValueError(f"Frozen witness roots missing from the active audit: {sorted(lost)[:20]}")
    # Section/namespace-aware theorem discovery; a frozen alias selector covers its target.
    aliases = alias_targets()
    covered = set(observed) | {aliases[name] for name in observed if name in aliases}
    own_theorems = set()
    for path, content in sources.items():
        if not path.is_relative_to(HERE) or path.name == 'Audit.lean':
            continue
        own_theorems.update(theorem_names(lean_code(content)))
    if own_theorems - covered:
        raise ValueError(f'Unaudited local theorem declarations: {sorted(own_theorems-covered)}')
    claims = json.loads((HERE/"claims.json").read_text())
    for row in claims["claims"]:
        for root in row["proof_roots"]:
            if not valid_root(root):
                raise ValueError(f"Malformed root: {row['id']}: {root!r}")
            if root not in observed:
                raise ValueError(f"Unaudited root: {row['id']}: {root}")
    command = [sys.executable,str(HERE/"inventory.py"),"--check"]
    if args.require_complete:
        command += ["--require-complete",args.require_complete]
    run(command)
    report = {
        "checked_at_utc":datetime.now(timezone.utc).isoformat(),
        "toolchain":(HERE/"lean-toolchain").read_text().strip(),
        "paper_fully_verified": {p:all(r["status"] in {"verified","evidence_checked","out_of_scope"}
                                     for r in claims["claims"] if r["paper"]==p)
                                 for p in ("red","irred")},
        "counts":{p:{s:sum(r["paper"]==p and r["status"]==s for r in claims["claims"])
                     for s in ("verified","partial","review","open","evidence_checked","out_of_scope")}
                  for p in ("red","irred")},
        "audited_roots":observed,
        "source_sha256":{str(p.relative_to(REPO)).replace("\\","/"):
                         hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "ledger_tools_sha256":{name:hashlib.sha256((HERE/name).read_bytes()).hexdigest() for name in ("inventory.py","scope.py","check.py","audit_layout.py")},
        "claims_sha256":hashlib.sha256((HERE/"claims.json").read_bytes()).hexdigest(),
        "papers_sha256":claims["papers_sha256"]}
    (HERE/"verification_report.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(f"Checked {len(sources)} Lean sources and {len(observed)} declaration roots. Full-paper status is recorded separately.")
    return 0

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError,OSError) as error:
        print(error,file=sys.stderr)
        raise SystemExit(1)
