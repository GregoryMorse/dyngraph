"""Check the repaired canonical Lake layout after the official comparisons.

Run in the same isolated workspace, sequentially, under the hard 8 GiB cap.
Only this task's extracted project/config and generated build outputs change.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workspace', required=True, type=Path)
    parser.add_argument('--lake-sha256', required=True)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    sys.path.insert(0, str(workspace))
    import server_build
    quotas = server_build.limits()
    verification = workspace / 'verification'
    read = lambda path: json.loads(path.read_text())
    official = read(verification / 'REFEREE_VERIFICATION_REPORT.json')
    assert official['success'] is True
    fresh = workspace / 'FRESH_LAKE_BUILD_REPORT.json'
    assert read(fresh)['success'] is True
    assert sha(fresh) == official['fresh_native_build_report_sha256']
    shutil.copyfile(fresh, verification / 'BASE_LAKE_BUILD_REPORT.json')
    project = Path(read(workspace / 'BOOTSTRAP_REPORT.json')['project'])
    shutil.copyfile(project / '.lake/publication-port/actual-environment-axioms.json',
        verification / 'NATIVE_ENVIRONMENT_AXIOMS.json')
    source = verification / 'current-lakefile.toml'
    assert sha(source) == args.lake_sha256
    target = project / 'development/referee_revision'
    target.mkdir(exist_ok=True)
    for name, expected in official['sources'].items():
        assert sha(verification / name) == expected
        shutil.copyfile(verification / name, target / name)
    shutil.copyfile(source, project / 'lakefile.toml')
    tool = server_build.TOOL
    command = [str(tool / 'bin/lake'), '--dir=' + str(project),
        '--packages=' + str(workspace / 'pinned-local-dependencies.json'), '--no-cache', 'check-build']
    start = time.monotonic()
    done = subprocess.run(command, cwd=project, capture_output=True, text=True, timeout=120)
    config = dict(success=done.returncode == 0, exit_code=done.returncode,
        command=command, output=done.stdout + done.stderr, seconds=time.monotonic()-start,
        limits=quotas, inputs={name: sha(project / name) for name in
            ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain')},
        dependency_revisions={entry['name']: entry['rev'] for entry in read(project / 'lake-manifest.json')['packages']},
        canonical_Lake_configuration_load_pass=done.returncode == 0)
    (verification / 'REFEREE_LAKE_CONFIGURATION_REPORT.json').write_text(json.dumps(config, indent=2) + '\n')
    assert done.returncode == 0, config
    server_build.build()
    assert read(fresh)['success'] is True
    shutil.copyfile(fresh, verification / 'FINAL_LAKE_BUILD_REPORT.json')
    shutil.copyfile(workspace / 'FRESH_LAKE_MODULES.jsonl', verification / 'FINAL_LAKE_MODULES.jsonl')
    index = dict(verifier_sha256=sha(Path(__file__)), files={name:sha(verification/name)
        for name in ('FINAL_LAKE_BUILD_REPORT.json','FINAL_LAKE_MODULES.jsonl',
            'BASE_LAKE_BUILD_REPORT.json','REFEREE_LAKE_CONFIGURATION_REPORT.json',
            'NATIVE_ENVIRONMENT_AXIOMS.json')})
    (verification/'FINAL_LAKE_EVIDENCE_INDEX.json').write_text(json.dumps(index,indent=2)+'\n')
    print('Canonical repaired layout and every configured source passed.', flush=True)


if __name__ == '__main__':
    main()
