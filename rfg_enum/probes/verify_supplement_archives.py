"""Stream-verify code artifact hashes and reject embedded manuscripts/caches."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile

from rfg_enum.make_supplement import is_private_submission_path

REPO=Path(__file__).resolve().parents[2]
GENERATED_TABLES={
    'lnf_paper/dom_bench_tables.tex',
    'lnf_paper/dom_tab_red640_body.tex',
    'lnf_paper/dom_tab_general_body.tex',
    'bfs_paper/tab_classes_rows.tex',
    'bfs_paper/tab_drift_rows.tex',
    'bfs_paper/tab_headroom_rows.tex',
    'bfs_paper/tab_order_rows.tex',
    'bfs_paper/tab_workload_rows.tex',
}


def verify(path: Path) -> dict:
    with zipfile.ZipFile(path) as archive:
        files=[row for row in archive.infolist() if not row.is_dir()]
        names=[row.filename for row in files]
        assert len(names)==len(set(names)), 'Duplicate archive entry'
        manifests=[name for name in names if PurePosixPath(name).name in {'MANIFEST.sha256','SHA256SUMS'}]
        assert len(manifests)==1, 'Exactly one checksum manifest is required'
        manifest=manifests[0]
        prefix=manifest[:-len(PurePosixPath(manifest).name)]
        expected={}
        for line in archive.read(manifest).decode('utf-8').splitlines():
            digest,name=line.split('  ',1)
            assert re.fullmatch('[0-9a-f]{64}',digest) and name not in expected
            expected[name]=digest
        assert set(names)=={prefix+name for name in expected}|{manifest}, 'Manifest coverage mismatch'
        for name,digest in expected.items():
            pure=PurePosixPath(name)
            assert not pure.is_absolute() and '..' not in pure.parts and '\\' not in name
            assert not is_private_submission_path(name), (name, 'Private submission material')
            assert not any(part in {'.git','.lake','__pycache__'} for part in pure.parts)
            manuscript=re.search(r'\.(tex|bib|bbl|pdf|docx?|odt)(?:\.[^/]*)?$',name,re.I)
            assert not manuscript or name in GENERATED_TABLES, name
            assert pure.suffix.lower() not in {'.zip','.tar','.tgz','.7z','.olean','.ilean','.ir','.o','.a','.so','.dll','.pyc'}, name
            actual=hashlib.sha256()
            with archive.open(prefix+name) as source:
                for block in iter(lambda:source.read(1024*1024),b''):
                    actual.update(block)
            assert actual.hexdigest()==digest, (name,'Checksum mismatch')
    result=hashlib.sha256()
    with path.open('rb') as source:
        for block in iter(lambda:source.read(1024*1024),b''):
            result.update(block)
    return {'path':path.relative_to(REPO).as_posix(),'bytes':path.stat().st_size,
            'sha256':result.hexdigest(),'payload_files':len(expected),
            'all_payload_hashes_verified':True,'manuscripts_included':False,
            'generated_table_sources':sorted(set(expected)&GENERATED_TABLES)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archives',nargs='*',type=Path)
    parser.add_argument('--report',type=Path)
    parser.add_argument('--all',action='store_true',help='Include the separate BFS and LNF project archives')
    args=parser.parse_args()
    defaults=['rfge_supplement_slim.zip','rfge_supplement_full.zip','dyndom_artifact.zip']
    if args.all:
        defaults+=['dynlnf_red_artifact.zip','dynlnf_irred_artifact.zip']
    paths=args.archives or [REPO/'artifacts'/name for name in defaults]
    rows=[verify(path.resolve()) for path in paths]
    if args.all and not args.archives:
        bfs = subprocess.check_output([
            sys.executable, '-B', str(REPO/'bfs/verify_current_supplement_archive.py'), '--inputs-only'
        ])
        rows.append(json.loads(bfs))
    report={'schema':'manuscript_free_code_artifacts_v1','success':True,'artifacts':rows,
            'note':'Generated benchmark table fragments are data artifacts, not manuscript sources.'}
    if args.report:
        args.report.write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
