"""Inspect each independent environment separately; never mix duplicate APIs."""
from pathlib import Path
import json
from build_explicit_interface import PROFILES, STRUCTURAL_RECORD_BODIES

ROOT = Path(__file__).resolve().parent
for profile, (_, stem, _) in PROFILES.items():
    directory = ROOT / ('explicit_' + profile)
    report = json.loads((directory / 'BUILD_REPORT.json').read_text())
    config = json.loads((directory / 'comparator.json').read_text())
    source = ('module\npublic meta import DeclarationBinderAudit\n'
        'public meta import RegisteredChallengeAudit\nimport all ' + stem + 'Challenge\n'
        'set_option maxHeartbeats 0\n\n#audit_declaration_binders [\n' +
        ',\n'.join('  ' + name for name in report['declarations']) +
        '\n] to "explicit_' + profile + '_binders.json"\n\n'
        '#audit_registered ' + stem + 'Challenge using [\n' +
        ',\n'.join('  ' + name for name in config['definition_names']) +
        '\n] to "explicit_' + profile + '_data.json"\n')
    if profile == 'structural_ports':
        source = source.replace('public meta import RegisteredChallengeAudit',
            'public meta import RegisteredRecordChallengeAudit')
        source = source.replace('#audit_registered ', '#audit_registered_records ')
        source = source.replace('\n] to "explicit_' + profile + '_data.json"',
            '\n] records [\n' + ',\n'.join('  ' + name for name in sorted(STRUCTURAL_RECORD_BODIES)) +
            '\n] to "explicit_' + profile + '_data.json"')
    assert len(source.splitlines()) <= 10000
    # The native principal/support audit is InspectPublicationStructure.
    # Never overwrite it with an inspector for the independent environment.
    prefix = 'InspectExplicit' if profile == 'principal_structure' else 'Inspect'
    (ROOT / (prefix + stem + '.lean')).write_bytes(source.encode())
    print(profile, len(source.splitlines()))
