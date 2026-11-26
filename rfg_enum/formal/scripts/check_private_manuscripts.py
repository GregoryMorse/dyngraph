"""Read-only guard for manuscript-format files in private research scopes.

This enforces the author's publication boundary, not a Palomar size rule.
It inspects one committed tree, including backup/original-edition directories;
it neither scans ignored local papers nor changes another project's files.
Published SCC reference sources are outside these private research scopes.
Archive members, earlier Git history, images and embedded text need separate
review. A passing path-format check is not a complete privacy certification.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import argparse
import json
import subprocess
import sys


PRIVATE_PREFIXES = (
    'bfs/formal/', 'lnf/formal/', 'dom/formal/', 'rfg_enum/',
    'bfs_paper/', 'lnf_paper/', 'dom_paper/', 'enum_paper/',
)
MANUSCRIPT_SUFFIXES = frozenset({'.tex', '.bib', '.bbl', '.pdf', '.doc', '.docx', '.odt'})


def guarded_path(path):
    lower = path.lower()
    return (any(lower.startswith(prefix) for prefix in PRIVATE_PREFIXES)
            and PurePosixPath(lower).suffix in MANUSCRIPT_SUFFIXES)


def inventory(records, commit):
    violations = []
    regular_files = excluded_links = 0
    for record in records:
        if not record:
            continue
        header, encoded_path = record.split(b'\t', 1)
        mode, kind, object_id = header.split()
        path = encoded_path.decode('utf-8')
        if (mode, kind) in ((b'120000', b'blob'), (b'160000', b'commit')):
            excluded_links += 1
            continue
        if mode not in (b'100644', b'100755') or kind != b'blob':
            raise ValueError('Unexpected Git tree entry: ' + path)
        regular_files += 1
        if guarded_path(path):
            violations.append(dict(path=path, git_blob=object_id.decode('ascii')))
    return dict(
        commit=commit,
        measurement='committed regular-file paths in fixed private research scopes',
        checked_regular_files=regular_files, excluded_links=excluded_links,
        private_prefixes=list(PRIVATE_PREFIXES),
        manuscript_suffixes=sorted(MANUSCRIPT_SUFFIXES),
        known_research_manuscript_formats_absent=not violations,
        violations=sorted(violations, key=lambda item: item['path']),
        archive_contents_checked=False, earlier_git_history_checked=False,
        ignored_or_untracked_local_papers_checked=False,
        image_purpose_or_embedded_text_checked=False,
        full_privacy_audit=False, repository_modified=False,
        official_workflow_result=False,
    )


def inspect(repository, revision='HEAD'):
    repository = Path(repository).resolve()
    command = ['git', '-c', 'safe.directory=' + repository.as_posix(),
               '-C', str(repository)]
    commit = subprocess.check_output(
        command + ['rev-parse', '--verify', revision + '^{commit}'], text=True).strip()
    tree = subprocess.check_output(command + ['ls-tree', '-r', '-z', commit])
    result = inventory(tree.split(b'\0'), commit)
    result['guard_script_sha256'] = sha256(Path(__file__).read_bytes()).hexdigest()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument('--revision', default='HEAD')
    parser.add_argument('--output', type=Path, help='Save this path-only report; no source files are copied.')
    parser.add_argument('--enforce', action='store_true')
    args = parser.parse_args()
    try:
        result = inspect(args.root, args.revision)
    except (OSError, ValueError, UnicodeError, subprocess.CalledProcessError) as error:
        print('Manuscript guard could not inspect the committed tree: ' + str(error), file=sys.stderr)
        return 2
    encoded = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_bytes(encoded.encode('utf-8'))
    print(encoded, end='')
    return int(args.enforce and not result['known_research_manuscript_formats_absent'])


if __name__ == '__main__':
    raise SystemExit(main())
