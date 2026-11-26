"""Measure proof-erased expression closure; never report it as a compact proof."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import re
import sys

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo',type=Path,default=Path(__file__).resolve().parents[4])
parser.add_argument('--reports',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args()
stage=args.reports.resolve()
repo=args.repo.resolve()
formal = repo/'rfg_enum/formal'
root = formal/'development/whole-paper-interface'
spec = importlib.util.spec_from_file_location('source_layout', repo/'rfg_enum/formal_source_layout.py')
layout = importlib.util.module_from_spec(spec)
spec.loader.exec_module(layout)
sha = json.loads((root/'SOURCE_SPLIT.json').read_text())['original_sha256']
source = layout.historical_comparison_source(root, 'Challenge.lean', sha).decode()
pattern = re.compile(r'(?m)^(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*(theorem|def|abbrev|structure|inductive|class)\s+([^\s(:{]+)')
hits = list(pattern.finditer(source))
prefix = 'ReducibleFlow.Formal.'
parts = {prefix+h[2]: (h[1], source[h.start():hits[i+1].start() if i+1 < len(hits) else len(source)])
         for i,h in enumerate(hits)}
report = json.loads((stage/'statement_dependencies.json').read_text())
data = {r['name']:r for r in report['declarations']}
constraints = {r['name']:r['selected_constraints'] for r in
               json.loads((root/'CONSTRAINED_IMPLEMENTATIONS.json').read_text())['implementations']}
rows = json.loads((root/'INTERFACE_COVERAGE.json').read_text())['rows']

def source_owner(name):
    while name not in parts and '.' in name:
        name = name.rsplit('.', 1)[0]
    return name if name in parts else None

constructors = {}
for name, entry in data.items():
    if entry['kind'] == 'constructor':
        constructors.setdefault(source_owner(name), []).append(name)

def closure(roots, mode):
    seen, pending, owners = set(), set(roots), set()
    while pending:
        name = pending.pop()
        if name in seen or name not in data:
            continue
        seen.add(name)
        entry = data[name]
        owner = source_owner(name)
        if owner:
            owners.add(owner)
        pending.update(entry[mode+'type_dependencies'])
        if entry['kind'] == 'definition':
            pending.update(entry[mode+'value_dependencies'])
        if entry['kind'] == 'inductive':
            pending.update(constructors.get(owner, []))
        # A computational implementation hole is never excused by this analysis.
        pending.update(constraints.get(name, []))
    return seen, owners

def measure(roots, mode):
    names, owners = closure(roots, mode)
    return dict(environment_declarations=len(names), source_declarations=len(owners),
                original_source_bytes=sum(len(parts[n][1].encode()) for n in owners),
                original_source_lines=sum(len(parts[n][1].splitlines()) for n in owners),
                selected_implementations=sum(n in constraints for n in names),
                names=sorted(owners))

roots = [n for row in rows for n in row['compared_declarations']]
missing = sorted(set(roots)-data.keys())
assert not missing, missing
before, after = measure(roots, ''), measure(roots, 'erased_')
observed = measure(roots, 'observation_')
summary = dict(diagnostic_only=True, source_sha256=sha,
    normalized_challenge_constructed=False, proof_bridge_complete=False,
    not_a_size_lower_bound=True, roots=len(roots),
    raw_dependency_closure=before, proof_erased_dependency_closure=after,
    observation_dependency_closure=observed,
    rows=[dict(id=row['id'], **measure(row['compared_declarations'], 'observation_')) for row in rows])
def compact(value):
    if isinstance(value,dict):
        return {k:compact(v) for k,v in value.items() if k!='names'}
    if isinstance(value,list):
        return [compact(v) for v in value]
    return value
args.output.write_text(json.dumps(compact(summary), indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ('rows','raw_dependency_closure','proof_erased_dependency_closure','observation_dependency_closure')}, indent=2))
for title, info in [('raw',before),('proof_erased',after),('observation_normalized',observed)]:
    print(title, {k:v for k,v in info.items() if k != 'names'})
for row in sorted(summary['rows'], key=lambda r:r['original_source_bytes'], reverse=True)[:8]:
    print(row['id'], row['source_declarations'], row['original_source_bytes'])
