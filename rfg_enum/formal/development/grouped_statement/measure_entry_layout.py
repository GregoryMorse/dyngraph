"""Measure shared-source entry layouts; this is not a verification receipt.

Every layout is built from the union of the recorded statement closures. The
normal emitter shares scopes and declarations without deleting formulas or
hypotheses. Generated diagnostic sources are temporary and are not promoted to
publication Challenges. Compilation, semantic completeness and verification
remain separate gates.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def merge_for_measurement(reports, formal):
    """Allow only the audit's root-sensitive `other`/theorem classification.

    Source module and dependency lists must still agree exactly. A promoted
    theorem must actually be a theorem in that same source. This changes no
    declaration, type, proof, input report or verification result.
    """
    declarations, roots, axioms, promotions = {}, [], {}, []
    for path in reports:
        report = json.loads(path.read_text(encoding="utf-8"))
        assert report["permitted_axioms_only"] is True
        assert report["whole_paper_complete"] is False
        for name in report["roots"]:
            if name not in roots:
                roots.append(name)
        for row in report["root_axioms"]:
            assert set(row["axioms"]) <= {"propext", "Quot.sound", "Classical.choice"}
            axioms[row["name"]] = row
        for row in report["declarations"]:
            name = row["name"]
            if name not in declarations:
                declarations[name] = dict(row)
                continue
            old = declarations[name]
            assert old["source_module"] == row["source_module"], name
            assert set(old["dependencies"]) == set(row["dependencies"]), name
            if old["kind"] == row["kind"]:
                continue
            assert {old["kind"], row["kind"]} == {"other", "theorem"}, (name, old, row)
            source = formal / (row["source_module"].replace(".", "/") + ".lean")
            if not source.is_file():
                source = Path(__file__).resolve().parent / source.name
            short = name.removeprefix("ReducibleFlow.Formal.").removeprefix("ReducibleFlow.Statement.")
            assert re.search(r"(?m)^(?:(?:public|private|protected)\s+)*theorem\s+" +
                             re.escape(short) + r"[\s({:]", source.read_text(encoding="utf-8")), name
            old["kind"] = "theorem"
            if name not in promotions:
                promotions.append(name)
    return dict(whole_paper_complete=False, diagnostic_union=True, permitted_axioms_only=True,
                roots=roots, root_axioms=list(axioms.values()), declarations=list(declarations.values())), promotions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    formal = root.parent.parent
    plan = json.loads(args.plan.read_text(encoding="utf-8"))
    rows = []
    for layout in plan["layouts"]:
        reports = [root / relative for relative in layout["reports"]]
        assert reports and all(path.is_file() for path in reports)
        row = {
            "name": layout["name"],
            "scope": layout["scope"],
            "inputs": [{"path": path.relative_to(root).as_posix(),
                        "sha256": digest(path)} for path in reports],
            "compiled": False,
            "compared": False,
            "independent_kernel_replay": False,
            "whole_paper_complete": False,
            "generated_sources_retained": False,
        }
        # The emitter records its input relative to this directory. A dedicated
        # TemporaryDirectory supplies that property without persistent copies.
        with tempfile.TemporaryDirectory(prefix="layout_measure_", dir=root) as directory:
            scratch = Path(directory)
            merged = scratch / "STATEMENT_DEPENDENCIES.json"
            dependencies, promotions = merge_for_measurement(reports, formal)
            merged.write_text(json.dumps(dependencies, indent=2) + "\n", encoding="utf-8")
            row["merged_dependency_sha256"] = digest(merged)
            row["source_confirmed_theorem_classification_merges"] = promotions
            row["merged_declarations"] = len(dependencies["declarations"])
            row["merged_roots"] = len(dependencies["roots"])
            built = subprocess.run([
                sys.executable, str(root / "build_program_interface.py"),
                "--formal", str(formal), "--report", str(merged),
                "--output", str(scratch / "output"),
                "--challenge", "MeasuredLayoutChallenge",
                "--solution", "MeasuredLayoutSolution",
                "--proof-module", "InspectPrincipalUnion"],
                text=True, encoding="utf-8", capture_output=True)
            if built.returncode:
                row["extraction_pass"] = False
                row["diagnostic"] = (built.stdout + built.stderr).strip()
            else:
                report = json.loads((scratch / "output" / "BUILD_REPORT.json")
                                    .read_text(encoding="utf-8"))
                row.update({key: report[key] for key in (
                    "lines", "bytes", "sha256", "theorem_targets",
                    "unconstrained_computational_definition_holes")})
                row["extraction_pass"] = True
                row["within_size_caps"] = report["lines"] <= 1000 and report["bytes"] <= 102400
                row["declaration_source_inputs"] = {
                    path: sha for path, sha in report["inputs"].items()
                    if not path.startswith(scratch.name + "/")}
        rows.append(row)
        print(json.dumps({key: value for key, value in row.items()
                          if key not in {"inputs", "declaration_source_inputs"}}, indent=2))
    result = {
        "kind": "shared_source_size_diagnostic_only",
        "whole_paper_complete": False,
        "registry_entry_complete": False,
        "plan_sha256": digest(args.plan),
        "generators": {name: digest(root / name) for name in (
            "measure_entry_layout.py", "build_program_interface.py")},
        "layouts": rows,
        "caveat": "Measured formulations only, not lower bounds on other mathematical formulations. "
                  "No compilation, independent verification, complete claim coverage or final entry fit is asserted.",
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
