"""Recheck the frozen LNF proof scope without redistributing the manuscripts."""
import json
import re
import subprocess
import sys

from verification_receipt import current_receipt


def main():
    from lnf_formal_layout import formal_root
    from audit_layout import audit_paths, audit_roots, parse_axiom_audit
    import check

    receipt, errors = current_receipt(public_checkout=True)
    if errors:
        raise ValueError("\n".join(errors))
    here = formal_root()
    sources = check.dependency_sources()
    unchecked = re.compile(
        r"\b(sorry|admit|axiom|native_decide|unsafe|extern)\b|debug\.skipKernelTC|implemented_by"
    )
    for path, content in sources.items():
        if unchecked.search(check.lean_code(content)):
            raise ValueError(f"Unchecked execution construct in {path}")

    lake = check.lake_executable()
    # The split audit parts import aliases outside the default LNF build.
    subprocess.run([lake, "build", "LNF", "+LNF.AuditAliases:olean"], cwd=here, check=True)
    logs = []
    for part in audit_paths():
        result = subprocess.run([lake, "env", "lean", "-j1", part], cwd=here,
                                stdout=subprocess.PIPE, encoding="utf-8")
        if result.returncode:
            # Lean sends elaboration errors to stdout; do not hide them in CI.
            errors = [line for line in result.stdout.splitlines() if "error:" in line]
            print(("\n".join(errors[:20]) or result.stdout)[-8000:], file=sys.stderr)
            result.check_returncode()
        logs.append(result.stdout)
    observed = parse_axiom_audit("".join(logs), audit_roots(), check.ALLOWED_AXIOMS)
    expected = {name: set(axioms) for name, axioms in receipt["audited_roots"].items()}
    if {name: set(axioms) for name, axioms in observed.items()} != expected:
        raise ValueError("Fresh LNF audit does not match the frozen selector and axiom sets")
    report = {
        "toolchain": receipt["toolchain"],
        "source_fingerprints_matched": len(sources),
        "fresh_audited_roots": len(observed),
        "manuscript_bytes_checked": False,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
