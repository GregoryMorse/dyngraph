"""Generate a native binder-order inspector for the current source candidates."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
groups = {
    'linked': ROOT / 'linked_recurrence/BUILD_REPORT.json',
    'structure': ROOT / 'registry_structure/BUILD_REPORT.json',
}
if (ROOT / 'core_recurrence/INVENTORY.json').is_file():
    groups['core'] = ROOT / 'core_recurrence/INVENTORY.json'
roots = list(dict.fromkeys(name for path in groups.values()
                          for name in json.loads(path.read_text())['declarations']))
source = ('module\npublic meta import DeclarationBinderAudit\n'
          'import all LinkedRecurrenceRoot\nimport all CardinalStructurePackages\n'
          + ('import all RecurrenceProducerPorts\n' if 'core' in groups else '') +
          'set_option maxHeartbeats 0\n\n#audit_declaration_binders [\n' +
          ',\n'.join('  ' + name for name in roots) +
          '\n] to "native_declaration_binders.json"\n')
assert len(source.splitlines()) <= 10000
(ROOT / 'InspectNativeDeclarationBinders.lean').write_bytes(source.encode())
print({'native_declarations': len(roots), 'inspector_lines': len(source.splitlines())})
