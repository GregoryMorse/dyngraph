"""Generate read-only diagnostics for the current structural declarations."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
report = json.loads((ROOT / 'structural_ports/PORT_DEPENDENCIES.json').read_text())
names = sorted(row['name'] for row in report['declarations'])
for side, imported in [('Native', 'StructuralDataPackages'),
                       ('Independent', 'StructuralPortsChallenge')]:
    text = ('module\npublic meta import CompareConstantDiagnostic\n'
            f'import all {imported}\n#definition_diagnostics [\n  ' +
            ',\n  '.join(names) +
            f'\n] to "{side.lower()}_structural_definitions.json"\n')
    (ROOT / f'Inspect{side}StructuralDefinitions.lean').write_bytes(text.encode())
print(f'Prepared {len(names)} exact declaration diagnostics per environment')
