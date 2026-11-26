"""Check the tracked LexBFS code candidate against its receipt and replay it."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
import zipfile


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT/'artifacts/dynlexbfs_code_candidate.zip'
RECEIPT = ROOT/'bfs/verification/current_code_supplement_214.json'
PRIVATE_SUFFIXES = {'.tex', '.bib', '.bbl', '.pdf', '.doc', '.docx', '.odt'}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(*, inputs_only=False):
    receipt = json.loads(RECEIPT.read_text(encoding='utf-8'))
    assert sha(ARCHIVE.read_bytes()) == receipt['archive_sha256']
    with zipfile.ZipFile(ARCHIVE) as archive:
        names = archive.namelist()
        assert len(names) == len(set(names)) == receipt['members']
        for name in names:
            path = PurePosixPath(name)
            assert (not path.is_absolute() and '..' not in path.parts
                    and '\\' not in name and ':' not in name and '.git' not in path.parts
                    and not name.endswith('/') and not name.startswith('bfs_paper/')
                    and path.suffix.lower() not in PRIVATE_SUFFIXES), name
        manifest = json.loads(archive.read('SUPPLEMENT_MANIFEST.json'))
        assert manifest['status'] == receipt['archive_status']
        assert manifest['source_commit'] == receipt['source_commit']
        assert manifest['raw_file_count'] == receipt['raw_benchmark_records']
        hashes = manifest['files_sha256']
        assert set(names) == set(hashes) | {'SUPPLEMENT_MANIFEST.json'}
        raw = [name for name in hashes if name.startswith('bfs/raw/')]
        sources = [name for name in hashes if name not in raw]
        assert len(raw) == receipt['raw_benchmark_records']
        assert len(sources) == manifest['source_files_total'] == receipt['source_files_total']
        for name, digest in hashes.items():
            content = archive.read(name)
            assert sha(content) == digest, name
            if name in sources:
                assert (ROOT/name).read_bytes() == content, ('stale source member', name)
        if inputs_only:
            return {'path': ARCHIVE.relative_to(ROOT).as_posix(),
                    'bytes': ARCHIVE.stat().st_size, 'sha256': receipt['archive_sha256'],
                    'payload_files': len(hashes), 'all_payload_hashes_verified': True,
                    'manuscripts_included': False, 'generated_table_sources': []}
        (ROOT/'tmp').mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(prefix='bfs-code-supplement-', dir=ROOT/'tmp') as folder:
            destination = Path(folder)
            archive.extractall(destination)
            subprocess.run([sys.executable, '-B',
                            str(destination/'bfs/replay_public_supplement.py')],
                           cwd=destination, check=True, timeout=1200)
    print('PASS: receipt hash, privacy, current source bytes, extracted regressions and benchmark replay.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs-only', action='store_true',
                        help='check source and payload hashes without rerunning benchmark drivers')
    args = parser.parse_args()
    report = verify(inputs_only=args.inputs_only)
    if report:
        print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
