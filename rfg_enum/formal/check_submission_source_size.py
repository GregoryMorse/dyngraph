"""Read-only size inventory of one committed monorepo snapshot.

The source-size warning uses regular Git blob bytes, excluding symlinks and
gitlinks as the documented checkout limit does. It is not a Palomar workflow
result or a measurement of ignored local files. No files are untracked,
deleted, rewritten or moved by this diagnostic.
"""
from pathlib import Path
import argparse
from collections import Counter
import json
import subprocess

LIMIT = 500*1024**2
POLICY = 'https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md'


def inventory(records,commit):
    areas,counts = Counter(),Counter()
    files = []
    symlinks = gitlinks = 0
    archive_bytes = 0
    for record in records:
        if not record:continue
        header,name = record.split(b'\t',1)
        mode,kind,object_id,size = header.split()
        if mode==b'120000':
            symlinks += 1
            continue
        if kind==b'commit':
            gitlinks += 1
            continue
        assert mode in (b'100644',b'100755') and kind==b'blob' and size.isdigit()
        path = name.decode('utf-8')
        value = int(size)
        area = path.split('/',1)[0]
        areas[area] += value
        counts[area] += 1
        files.append((value,path))
        if path.lower().endswith(('.zip','.tar','.tgz','.gz','.xz','.7z')):
            archive_bytes += value
    total = sum(areas.values())
    return dict(commit=commit,measurement='sum of committed regular-file blob bytes',
        regular_files=len(files),regular_file_blob_bytes=total,
        excluded_symlinks=symlinks,gitlinks=gitlinks,
        documented_checkout_limit_bytes=LIMIT,over_limit_by_bytes=max(0,total-LIMIT),
        snapshot_fits_blob_size_envelope=total<=LIMIT,
        archive_blob_bytes=archive_bytes,
        areas=[dict(path=path,bytes=value,regular_files=counts[path]) for path,value in areas.most_common()],
        largest_files=[dict(path=path,bytes=value) for value,path in sorted(files,reverse=True)[:20]],
        policy_url=POLICY,policy_checked_on='2026-11-05',
        actual_checkout_filter_or_EOL_measurement=False,official_workflow_run=False,
        repository_modified=False,other_projects_modified=False)


def inspect(repository,revision='HEAD'):
    command = ['git','-c','safe.directory='+repository.as_posix()]
    commit = subprocess.check_output(command+['rev-parse','--verify',revision+'^{commit}'],
        cwd=repository,text=True).strip()
    data = subprocess.check_output(command+['ls-tree','-r','-l','-z',commit],cwd=repository)
    return inventory(data.split(b'\0'),commit)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--revision',default='HEAD')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--enforce',action='store_true',help='Exit nonzero when the committed blob-size envelope exceeds the cap.')
    args = parser.parse_args()
    result = inspect(Path(__file__).resolve().parents[2],args.revision)
    encoded = (json.dumps(result,indent=2)+'\n').encode('utf-8')
    if args.output:args.output.write_bytes(encoded)
    print(encoded.decode('utf-8'))
    if args.enforce and not result['snapshot_fits_blob_size_envelope']:
        raise SystemExit(1)
