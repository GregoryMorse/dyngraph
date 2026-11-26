"""Extract the Gamma mathematical interface without copying its proof algorithms.

The kernel supplies statement/data dependencies. Only proposition proofs become
holes; counting definitions and arithmetic bodies are retained. This is one
principal counting group, not yet a whole-paper release.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.machinery
import importlib.util
import json
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--formal", type=Path, required=True)
args = parser.parse_args()
formal = args.formal.resolve()
root = Path(__file__).resolve().parent
out = root / "gamma"
out.mkdir(exist_ok=True)
report_path = out / "STATEMENT_DEPENDENCIES.json"
report = json.loads(report_path.read_text(encoding="utf-8"))
loader = importlib.machinery.SourceFileLoader("gamma_port_syntax",
    str(formal / "evidence/migration/prepare_port.py.txt"))
spec = importlib.util.spec_from_loader(loader.name, loader)
syntax = importlib.util.module_from_spec(spec)
loader.exec_module(syntax)
pattern = re.compile(r"(?m)^(?:@\[[^\n]*\]\s+)?"
    r"(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|def|abbrev|structure|inductive|class|instance)\s+([^\s(:{]+)")


def declarations(text):
    masked = syntax.masked(text)
    starts = list(pattern.finditer(masked))
    context = '\n'.join(re.findall(r'(?m)^(?:universe|variable)\b[^\n]*',
        text[:starts[0].start()] if starts else text))
    result = {}
    for index, hit in enumerate(starts):
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        boundary = re.search(r"(?m)^(?:end(?:\s+[\w.]+)?|section(?:\s+[\w.]+)?|"
            r"variable\b.*|universe\b.*|namespace\b.*|open\b.*|#print\b.*|"
            r"set_option\b.*|attribute\b.*)\s*$", masked[hit.end():end])
        if boundary:
            end = hit.end() + boundary.start()
        value = text[hit.start():end].rstrip() + "\n"
        value = re.sub(r"\n[ \t]*/-(?:(?!-/).)*-/[ \t\r\n]*$", "\n", value, flags=re.S)
        if hit[1] in {"theorem", "instance"}:
            assignment = re.search(r"\s:=\s", syntax.masked(value))
            assert assignment, hit[2]
            value = value[:assignment.start()] + " := by sorry\n"
        result[hit[2]] = dict(kind=hit[1], text=value, context=context)
    return result


inputs = {report_path.relative_to(root).as_posix(): hashlib.sha256(report_path.read_bytes()).hexdigest(),
    Path(__file__).name: hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
parsed, selected, keys = {}, {}, {}
for row in report["declarations"]:
    prefix = next(p for p in ("ReducibleFlow.Formal.", "ReducibleFlow.Statement.")
                  if row["name"].startswith(p))
    module = row["source_module"]
    if module not in parsed:
        relative = Path(module.replace(".", "/") + ".lean")
        path = root / relative
        if not path.is_file():
            path = formal / relative
        inputs[path.relative_to(formal).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
        parsed[module] = declarations(path.read_text(encoding="utf-8"))
    tail = row["name"].removeprefix(prefix)
    while tail not in parsed[module] and "." in tail:
        tail = tail.rsplit(".", 1)[0]
    assert tail in parsed[module], (row["name"], module)
    selected[prefix + tail] = parsed[module][tail]
    keys[row["name"]] = prefix + tail

dependencies = {name: set() for name in selected}
for row in report["declarations"]:
    key = keys[row["name"]]
    dependencies[key].update(keys[d] for d in row["dependencies"] if d in keys and keys[d] != key)
for name, declaration in selected.items():
    tokens = set(re.findall(r"[\w.]+", syntax.masked(declaration["text"])))
    tokens.update(token.split('.', 1)[0] for token in list(tokens))
    namespace = name.rsplit(".", 1)[0]
    # Lean's module format hides local proof bodies behind opaque _proof_N
    # declarations. Retain the named source-level proof dependencies as well.
    dependencies[name].update(other for other, row in selected.items()
        if other != name and row['kind'] in {'theorem', 'instance'}
        and other.rsplit('.', 1)[0] == namespace and other.rsplit('.', 1)[1] in tokens)
for name, requirements in {
    'gammaPartitionCensus': ['gamma_choice_finite', 'finitePartitionBlock'],
    'gammaInverseSum': ['finitePartitions'],
    'gammaPhysicalCensus': ['finiteSomewhereGraphs', 'gammaOrbitFinite'],
}.items():
    dependencies['ReducibleFlow.Statement.'+name].update(
        'ReducibleFlow.Statement.'+requirement for requirement in requirements)

chunks = ["module\npublic import Mathlib.SetTheory.Cardinal.Finite\n"
    "public import Mathlib.Data.Nat.Choose.Sum\npublic import Init.GrindInstances.Ring.Fin\n\n"
    "/-! Full Gamma inverse-contraction group; not the combined whole-paper interface. -/\n"
    "@[expose] public section\nnoncomputable section\n"]
emitted = set()
for namespace in ("Formal", "Statement"):
    if namespace == "Formal":
        chunks.append("section NativeArithmeticInstances\n"
            "attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat\n")
    chunks.append(f"namespace ReducibleFlow.{namespace}\nopen Classical\n")
    if namespace == "Statement":
        chunks.append("open ReducibleFlow.Formal\nopen scoped BigOperators\n")
    pending = [name for name in selected if name.startswith(f"ReducibleFlow.{namespace}.")]
    while any(name not in emitted for name in pending):
        ready = [name for name in pending if name not in emitted and dependencies[name] <= emitted]
        assert ready, {name: sorted(dependencies[name] - emitted) for name in pending if name not in emitted}
        name = ready[0]
        # Exact Comparator also compares declared universe-parameter names.
        # Preserve each source module's universe/implicit-variable context;
        # a shared guessed context silently changes otherwise identical types.
        value = selected[name]['text']
        if name in {'ReducibleFlow.Statement.finitePartitionBlock',
                    'ReducibleFlow.Statement.finiteSomewhereGraphs',
                    'ReducibleFlow.Statement.finitePartitions'}:
            # The original proof uses this section parameter. A sorry proof
            # does not, so make it explicit rather than dropping a hypothesis.
            short = name.rsplit('.', 1)[1]
            value = value.replace('instance '+short, 'instance '+short+' [Finite V]', 1)
        chunks.append('section\n' + selected[name]['context'] + '\n' + value + 'end\n\n')
        if name.endswith((".gamma_choice_finite", ".gamma_label_iso_finite")):
            chunks.append(f"attribute [local instance] {name.rsplit('.', 1)[1]}\n\n")
        emitted.add(name)
    chunks.append(f"end ReducibleFlow.{namespace}\n\n")
    if namespace == "Formal":
        chunks.append("end NativeArithmeticInstances\n\n")

claim = "".join(chunks).rstrip() + "\n"
(out / "GammaChallenge.lean").write_bytes(claim.encode())
(out / "GammaSolution.lean").write_bytes(b"module\npublic import GammaBoundaryPackages\n")
auxiliary_proofs = sorted(row['name'] for row in report['declarations']
    if row['kind'] == 'auxiliary_proof')
named_targets = sorted(name for name, row in selected.items() if row["kind"] in {"theorem", "instance"})
targets = sorted(set(named_targets) | set(auxiliary_proofs))
config = dict(challenge_module="GammaChallenge", solution_module="GammaSolution",
    theorem_names=targets, definition_names=[], permitted_axioms=["propext", "Quot.sound", "Classical.choice"])
(out / "comparator.json").write_bytes((json.dumps(config, indent=2) + "\n").encode())
summary = dict(whole_paper_complete=False, lines=len(claim.splitlines()), bytes=len(claim.encode()),
    sha256=hashlib.sha256(claim.encode()).hexdigest(), theorem_targets=len(targets),
    proposition_only_compiler_auxiliaries=auxiliary_proofs,
    named_proposition_targets=named_targets,
    unconstrained_computational_definition_holes=0, inputs=inputs, declarations=sorted(selected))
(out / "BUILD_REPORT.json").write_bytes((json.dumps(summary, indent=2) + "\n").encode())
print(json.dumps({k: v for k, v in summary.items() if k not in {"inputs", "declarations"}}, indent=2))
