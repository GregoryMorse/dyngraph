"""Union existing statement-closure reports without inventing declarations.

This is a source-size diagnostic input, not a new proof or verification gate.
Conflicting declaration signatures/dependency closures are rejected.
"""
from pathlib import Path
import argparse
import hashlib
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('reports', nargs='+', type=Path)
args = parser.parse_args()
declarations, axioms, roots, provenance = {}, {}, [], []
for path in args.reports:
    report = json.loads(path.read_text(encoding='utf-8'))
    assert report['permitted_axioms_only'] is True and report['whole_paper_complete'] is False
    provenance.append({'path': str(path), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()})
    for name in report['roots']:
        if name not in roots:
            roots.append(name)
    for row in report['root_axioms']:
        assert set(row['axioms']) <= {'propext', 'Quot.sound', 'Classical.choice'}
        axioms[row['name']] = row
    for row in report['declarations']:
        if row['name'] in declarations:
            old = declarations[row['name']]
            assert old['kind'] == row['kind'] and old['source_module'] == row['source_module']
            assert set(old['dependencies']) == set(row['dependencies']), row['name']
        else:
            declarations[row['name']] = row
result = dict(whole_paper_complete=False, diagnostic_union=True, permitted_axioms_only=True,
    roots=roots, root_axioms=list(axioms.values()), declarations=list(declarations.values()),
    provenance=provenance)
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(json.dumps({'declarations': len(declarations), 'roots': len(roots), 'diagnostic_only': True}))
