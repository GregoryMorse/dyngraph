"""Derive the dependency lock from the exact pinned upstream mathlib manifest.

No cache is downloaded, no package is installed and no proof is compiled.
The canonical Lake loader must still check the resulting configuration.
"""
from pathlib import Path
import argparse
import hashlib
import json
import tomllib
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
REV = 'c55e6e786f49471c72fbddbec5415808896aec1e'
URL = f'https://raw.githubusercontent.com/leanprover-community/mathlib4/{REV}/lake-manifest.json'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    config = tomllib.loads((ROOT/'lakefile.toml').read_text(encoding='utf-8'))
    requirement = next(row for row in config['require'] if row['name'] == 'mathlib')
    assert requirement['rev'] == REV and requirement['git'] == 'https://github.com/leanprover-community/mathlib4.git'
    with urllib.request.urlopen(URL, timeout=20) as response:
        source = response.read(2*1024**2 + 1)
    assert len(source) <= 2*1024**2
    upstream = json.loads(source)
    dependencies = upstream['packages']
    assert dependencies and len({row['name'] for row in dependencies}) == len(dependencies)
    for row in dependencies:
        assert row['type'] == 'git' and len(row['rev']) == 40
        row['inherited'] = True
    dependencies.append(dict(url=requirement['git'], type='git', subDir=None,
        scope='', rev=REV, name='mathlib', manifestFile='lake-manifest.json',
        inputRev=REV, inherited=False, configFile='lakefile.lean'))
    result = dict(version=upstream['version'], packagesDir='.lake/packages',
        packages=dependencies, name='enumFormal', lakeDir='.lake', fixedToolchain=False)
    encoded = (json.dumps(result, indent=2)+'\n').encode()
    receipt = dict(upstream_url=URL, upstream_manifest_sha256=hashlib.sha256(source).hexdigest(),
        generated_manifest_sha256=hashlib.sha256(encoded).hexdigest(),
        dependency_packages=len(dependencies), upstream_git_revisions_preserved=True,
        caches_downloaded=False, package_install_performed=False,
        canonical_Lake_load_pass=False, clean_build_pass=False)
    if args.apply:
        (ROOT/'lake-manifest.json').write_bytes(encoded)
        (ROOT/'palomar/DEPENDENCY_LOCK_SOURCE.json').write_bytes((json.dumps(receipt, indent=2)+'\n').encode())
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
