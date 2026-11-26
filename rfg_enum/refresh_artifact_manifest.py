"""Verify current RFG bundles and replace the stale, mixed-project index.

This index describes ZIP payload integrity, not a new Lean build, a registry
faithfulness pass or release readiness. It never modifies other projects.
"""
from pathlib import Path
import argparse
from datetime import date
import hashlib
import json
import zipfile

from rfg_enum.make_supplement import is_private_submission_path

ROOT = Path(__file__).resolve().parents[1]


def stream_sha(stream):
    digest = hashlib.sha256()
    for chunk in iter(lambda:stream.read(1024*1024),b''):
        digest.update(chunk)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--date', type=date.fromisoformat, default=date.today())
    args = parser.parse_args()
    rows = []
    for variant in ('slim','full'):
        path = ROOT/'artifacts'/('rfge_supplement_'+variant+'.zip')
        with zipfile.ZipFile(path) as archive:
            assert archive.testzip() is None
            names = archive.namelist()
            assert len(names) == len(set(names))
            manifest_name = 'rfge_supplement/MANIFEST.sha256'
            lines = archive.read(manifest_name).decode().splitlines()
            expected = {'rfge_supplement/'+name:digest
                for digest,name in (line.split('  ',1) for line in lines)}
            assert len(expected) == len(lines), 'Repeated payload manifest entry'
            assert set(expected) == set(names)-{manifest_name}
            for name,digest in expected.items():
                with archive.open(name) as member_stream:
                    assert stream_sha(member_stream) == digest, name
                member = Path(name)
                assert name.startswith('rfge_supplement/') and '..' not in member.parts, name
                assert not is_private_submission_path(name.removeprefix('rfge_supplement/')), name
                assert not ({'.lake','__pycache__','.git','enum_paper'} & set(member.parts)), name
                assert member.suffix.lower() not in {'.tex','.bib','.bbl','.pdf','.olean','.ilean','.pyc'}, name
            with path.open('rb') as stream:
                digest = stream_sha(stream)
            rows.append(dict(path=path.relative_to(ROOT).as_posix(),bytes=path.stat().st_size,
                sha256=digest,payload_files=len(expected),
                all_payload_hashes_verified=True,manuscripts_included=False,build_caches_included=False,
                private_submission_files_included=False))
    report = dict(schema='rfge_manuscript_free_artifacts_v2',success=True,date=args.date.isoformat(),
        scope='RFG code, data and proof evidence only; excludes private submission and referee working files.',
        integrity_only=True, fresh_Lean_build=False, registry_revision_complete=False,
        artifacts=rows)
    target = ROOT/'artifacts/rfge_supplement_manifest.json'
    target.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8',newline='\n')
    print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
