"""Sequential relocation checks; no Lean compilation or research claim change."""
from __future__ import annotations
import argparse
import ast
import hashlib
import importlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'dom'))
from dom_layout import source_matches_receipt
from tools.migrate_layout import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    moved = verify()
    report = json.loads((ROOT / 'dom/RELOCATION_20261111.json').read_text(encoding='utf-8'))
    parsed = 0
    for row in report['moves']:
        if row['new'].endswith('.py'):
            ast.parse((ROOT / row['new']).read_text(encoding='utf-8'), filename=row['new'])
            parsed += 1
    receipts = hashes = 0
    for path in sorted((ROOT / 'dom').glob('*.json')):
        if path.name.startswith('RELOCATION_'):
            continue
        data = json.loads(path.read_text(encoding='utf-8'))
        if not isinstance(data, dict) or not isinstance(data.get('source_sha256'), dict):
            continue
        receipts += 1
        for filename, expected in data['source_sha256'].items():
            assert source_matches_receipt(ROOT / 'dom' / filename, expected), (path.name, filename)
            hashes += 1
    for module in ('lnf_bench_dommethods', 'lnf_bench_domrealcfg', 'lnf_dom_baselines',
                   'lnf_probe_lazy_parking', 'dom_family_query_gate', 'dom_results_tables'):
        importlib.import_module(module)
    artifact = importlib.import_module('make_dom_artifact')
    members = artifact.MANIFEST + artifact._sample_cfg_entries()
    for filename, reason in members:
        assert (ROOT / filename).is_file(), filename
        assert not filename.startswith('dom_paper/'), filename
        assert Path(filename).suffix.lower() not in {'.tex', '.bib', '.bbl', '.pdf', '.doc', '.docx', '.odt'}, filename
    commands = [
        ([sys.executable, '-I', 'dom/tools/check.py'], ROOT),
        ([sys.executable, 'dom/dom_cached_failure.py', '--check-artifacts'], ROOT),
        ([sys.executable, '-m', 'unittest', 'test_private_manuscripts'], ROOT / 'rfg_enum/formal'),
        ([sys.executable, 'dom/dom_family_query_gate_audit.py', '--random', '5',
          '--output', str(args.output.parent / 'gate_results.json')], ROOT),
    ]
    checks = []
    for command, cwd in commands:
        print('CHECK', ' '.join(command), flush=True)
        result = subprocess.run(command, cwd=cwd, text=True, capture_output=True)
        print(result.stdout, end='', flush=True)
        print(result.stderr, end='', file=sys.stderr, flush=True)
        checks.append(dict(command=command, cwd=cwd.relative_to(ROOT).as_posix(),
                           exit_code=result.returncode, stdout=result.stdout, stderr=result.stderr))
        assert result.returncode == 0, command
    verify()  # No checker is allowed to overwrite historical inputs.
    summary = dict(status='PASS', date='2026-11-11', relocation=moved,
        parsed_moved_python=parsed, historical_manifests=receipts,
        historical_source_hashes=hashes, artifact_inventory_members=len(members),
        imported_modules=6, commands=checks,
        lean_compiled=False, new_lean_proof_verification_claimed=False,
        general_decremental_bound_closed=False,
        scope='Layout/import/provenance checks, unchanged formal sources, existing theorem status preserved')
    args.output.write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({k: v for k, v in summary.items() if k != 'commands'}, indent=2))


if __name__ == '__main__':
    main()
