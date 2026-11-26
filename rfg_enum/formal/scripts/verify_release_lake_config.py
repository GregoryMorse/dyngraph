"""Capped Linux configuration-only probe using already pinned dependency trees.

Path overrides are used only for this offline loader test. The published lock
remains Git-pinned; this is explicitly NOT a fresh proof build or public CI.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workspace', type=Path, required=True)
    parser.add_argument('--toolchain', type=Path, required=True)
    args = parser.parse_args()
    base = args.workspace.resolve()
    group = next(line.split('::', 1)[1] for line in Path('/proc/self/cgroup').read_text().splitlines() if line.startswith('0::'))
    cg = Path('/sys/fs/cgroup')/group.lstrip('/')
    limits = {name:(cg/name).read_text().strip() for name in ('memory.max','memory.swap.max','pids.max')}
    assert 0 < int(limits['memory.max']) <= 8*1024**3 and limits['memory.swap.max'] == '0'
    assert 0 < int(limits['pids.max']) <= 64
    project = base/'release-config-check'
    project.mkdir(exist_ok=True)
    sources = {'lakefile.toml':'release-lakefile.toml',
               'lake-manifest.json':'release-lake-manifest.json', 'lean-toolchain':'release-lean-toolchain'}
    for name, uploaded in sources.items():
        shutil.copyfile(base/uploaded, project/name)
    lock = json.loads((project/'lake-manifest.json').read_text())
    overrides, revisions = [], {}
    for entry in lock['packages']:
        directory = base/'mathlib' if entry['name'] == 'mathlib' else base/'mathlib/.lake/packages'/entry['name']
        actual = subprocess.check_output(['git','-C',str(directory),'rev-parse','HEAD'], text=True).strip()
        assert actual == entry['rev'], (entry['name'], actual, entry['rev'])
        revisions[entry['name']] = actual
        overrides.append(dict(name=entry['name'], scope=entry.get('scope',''), type='path',
            dir=str(directory), inherited=entry['inherited'],
            configFile=entry['configFile'], manifestFile=entry['manifestFile']))
    override = project/'offline-package-overrides.json'
    override.write_text(json.dumps(dict(version=lock['version'], packages=overrides)))
    lake = args.toolchain/'bin/lake'
    environment = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE='1')
    environment['PATH'] = str(args.toolchain/'bin') + ':' + environment.get('PATH','')
    command = [str(lake), '--dir='+str(project), '--packages='+str(override), '--no-cache', 'check-build']
    started = time.time()
    completed = subprocess.run(command, text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, timeout=240, env=environment)
    report = dict(success=completed.returncode == 0, exit_code=completed.returncode,
        command=command, output=completed.stdout, seconds=time.time()-started, limits=limits,
        inputs={name:sha(project/name) for name in sources}, dependency_revisions=revisions,
        canonical_Lake_configuration_load_pass=completed.returncode == 0,
        dependency_mode='Existing exact-revision sources via explicit path overrides; publication lock remains Git-pinned.',
        caches_downloaded=False, clean_build_pass=False, public_CI_pass=False,
        proof_compilation_performed=False)
    (base/'release-lake-config-report.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2), flush=True)
    raise SystemExit(completed.returncode)


if __name__ == '__main__':
    main()
