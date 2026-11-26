"""Review the authorized config adapter, including fail-closed tampering tests."""
import copy
import json
from pathlib import Path
import sys
import tomllib
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO))
from rfg_enum.formal_build_provenance import _configuration_semantics, verified_build_configuration
from rfg_enum.formal_evidence import verified_port


def main():
    root = REPO / 'rfg_enum/formal'
    generated = json.loads((root/'PORT_MANIFEST.json').read_text())['generated_sha256']
    old = tomllib.loads((root/'evidence/port_config/lakefile.toml.txt').read_text())
    live = tomllib.loads((root/'lakefile.toml').read_text())
    positive = verified_port()['build_configuration_provenance']
    tests = []

    def rejects(label, thunk):
        try:
            thunk()
        except (AssertionError, FileNotFoundError, KeyError, ValueError):
            tests.append(label)
        else:
            raise AssertionError('Tampering accepted: '+label)

    changed = copy.deepcopy(live)
    changed['lean_lib'][0]['roots'].pop()
    rejects('removed original proof root', lambda: _configuration_semantics(old, changed))
    changed = copy.deepcopy(live)
    changed['require'][0]['rev'] = '0'*40
    rejects('changed dependency revision', lambda: _configuration_semantics(old, changed))
    changed = copy.deepcopy(live)
    changed['leanOptions'] = {'debug.skipKernelTC': True}
    rejects('added compiler options', lambda: _configuration_semantics(old, changed))

    original_bytes = Path.read_bytes
    for label, target in [
        ('changed frozen config', root/'evidence/port_config/lakefile.toml.txt'),
        ('changed live dependency lock', root/'lake-manifest.json'),
        ('changed checked proof source', root/'BasicIdentities.lean'),
    ]:
        def damaged(path, target=target):
            value = original_bytes(path)
            return value+b'\n-- changed\n' if path == target else value
        with patch.object(Path, 'read_bytes', damaged):
            rejects(label, lambda: verified_build_configuration(root, generated))
    original_text = Path.read_text
    config_receipt = root / ('development/referee_revision/evidence/REFEREE_LAKE_CONFIGURATION_REPORT.json'
        if (root/'palomar/ACTIVE_RELEASE.json').is_file() else 'palomar/LAKE_CONFIGURATION_REPORT.json')
    def missing_report(path, *args, **kwargs):
        if path == config_receipt:
            raise FileNotFoundError(path)
        return original_text(path, *args, **kwargs)
    with patch.object(Path, 'read_text', missing_report):
        rejects('missing configuration receipt', lambda: verified_build_configuration(root, generated))
    result = dict(success=True, tampering_cases_rejected=tests,
        configuration_provenance=positive, frozen_manifest_or_proof_sources_modified=False,
        new_Lean_compilation=False, fresh_build_or_public_CI_claimed=False)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
