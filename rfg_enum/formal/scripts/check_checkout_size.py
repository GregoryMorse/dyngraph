"""Measure an actual checkout before Palomar builds or dependency downloads.

Unlike the committed-blob diagnostic, this counts on-disk regular-file sizes.
Only the root .git entry and symbolic links/junctions are excluded. Ignored
files, archives, nested projects and development sources are NOT exempt.
Run on a fresh checkout: this script does not claim the input tree is clean.
It reads metadata only and never deletes, untracks or rewrites repository files.
"""
from collections import Counter
from pathlib import Path
import argparse
import json
import os
import stat

LIMIT = 500*1024**2
POLICY = 'https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md'


def is_junction(metadata):
    # Windows mount-point reparse tags identify junctions even on Python
    # versions without Path.is_junction; Linux stat results have no such tag.
    return getattr(metadata,'st_reparse_tag',None)==0xA0000003


def summary(total,files,links,areas):
    return dict(measurement='actual regular-file logical sizes in the supplied checkout',
        regular_file_bytes=total,regular_files=files,excluded_links=links,
        documented_checkout_limit_bytes=LIMIT,
        over_limit_by_bytes=max(0,total-LIMIT),fits_checkout_size_envelope=total<=LIMIT,
        areas=[dict(path=name,bytes=value) for name,value in areas.most_common()],
        complete_metadata_scan=True,input_cleanliness_verified=False,
        excludes_only_root_git_and_links=True,official_workflow_result=False,
        repository_modified=False,policy_url=POLICY)


def measure(repository):
    repository = Path(repository)
    if repository.is_symlink() or not repository.is_dir() or is_junction(repository.lstat()):
        raise ValueError('The checkout root must be a real directory, not a symbolic link.')
    pending = [(repository,None)]
    total = files = links = 0
    areas = Counter()
    while pending:
        directory,area = pending.pop()
        with os.scandir(directory) as entries:
            for entry in entries:
                if area is None and entry.name=='.git':
                    continue
                if entry.is_symlink():
                    links += 1
                    continue
                metadata = entry.stat(follow_symlinks=False)
                if is_junction(metadata):
                    links += 1
                    continue
                name = area if area is not None else entry.name
                if stat.S_ISDIR(metadata.st_mode):
                    pending.append((Path(entry.path),name))
                elif stat.S_ISREG(metadata.st_mode):
                    total += metadata.st_size
                    files += 1
                    areas[name] += metadata.st_size
                else:
                    raise ValueError('Unexpected nonregular, nonlink checkout entry: '+entry.path)
    return summary(total,files,links,areas)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[3])
    parser.add_argument('--enforce',action='store_true',help='Exit nonzero above the fixed 500-MiB envelope.')
    args = parser.parse_args()
    result = measure(args.root)
    print(json.dumps(result,indent=2))
    if args.enforce and not result['fits_checkout_size_envelope']:
        return 1
    return 0


if __name__=='__main__':
    raise SystemExit(main())
