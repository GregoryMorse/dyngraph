"""Inventory one committed monorepo snapshot, without copying or deleting it.

This diagnoses size/privacy gates before an expensive fresh checkout build.
Committed blob totals are not an actual checkout measurement. Ignored local
manuscripts and other projects' dirty work are intentionally not inspected.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
import subprocess

from check_private_manuscripts import inspect


def inventory(repository, revision='HEAD'):
    repository = Path(repository).resolve()
    command = ['git', '-c', 'safe.directory=' + repository.as_posix(), '-C', str(repository)]
    commit = subprocess.check_output(command + ['rev-parse', revision + '^{commit}'], text=True).strip()
    tree = subprocess.check_output(command + ['ls-tree', '-r', '-l', '-z', commit])
    areas, archives, large = Counter(), [], []
    total = count = 0
    for item in tree.split(b'\0'):
        if not item:
            continue
        header, name = item.split(b'\t', 1)
        mode, kind, object_id, size = header.split()
        if mode not in (b'100644', b'100755') or kind != b'blob':
            continue
        name, size = name.decode(), int(size)
        total += size
        count += 1
        areas[name.split('/')[0]] += size
        record = dict(path=name, bytes=size, git_blob=object_id.decode())
        if Path(name).suffix.lower() in {'.zip', '.7z', '.tar', '.tgz', '.gz'}:
            archives.append(record)
        if size > 5*1024**2:
            large.append(record)
    privacy = inspect(repository, commit)
    limit = 500*1024**2
    return dict(commit=commit, measurement='committed regular-file blob metadata; not a fresh checkout',
        regular_files=count, regular_file_blob_bytes=total, documented_checkout_limit_bytes=limit,
        blob_sum_fits_size_envelope=total <= limit, over_limit_by_bytes=max(0,total-limit),
        archive_blob_bytes=sum(row['bytes'] for row in archives),
        archive_count=len(archives), largest_archives=sorted(archives, key=lambda row:-row['bytes'])[:30],
        largest_regular_files=sorted(large, key=lambda row:-row['bytes'])[:30],
        areas=[dict(path=name,bytes=size) for name,size in areas.most_common()],
        private_manuscript_path_guard=privacy,
        actual_fresh_checkout_measured=False, public_CI_pass=False,
        deleted_or_untracked_files=[], unrelated_dirty_work_changed=False,
        disposition='Do not run an expensive release build until the repository envelope and private-manuscript boundary have an approved remedy.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = inventory(args.root)
    if args.output:
        args.output.write_bytes((json.dumps(result, indent=2)+'\n').encode())
    print(json.dumps(dict(commit=result['commit'], blob_bytes=result['regular_file_blob_bytes'],
        blob_sum_fits_size_envelope=result['blob_sum_fits_size_envelope'],
        private_manuscript_paths=len(result['private_manuscript_path_guard']['violations']),
        repository_modified=False, public_CI_pass=False), indent=2))
