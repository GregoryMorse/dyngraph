"""Read declaration kinds from current NDJSON exports without recompilation."""
from pathlib import Path
import argparse
import hashlib
import json


def inspect(path, requested):
    names = {0: ''}
    declarations = []
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for line in stream:
            digest.update(line)
            row = json.loads(line)
            if 'in' in row:
                part = row.get('str', row.get('num'))
                prefix = names[part['pre']]
                tail = part['str'] if 'str' in part else str(part['i'])
                names[row['in']] = prefix + ('.' if prefix else '') + tail
            elif 'ie' not in row and 'il' not in row:
                for kind, value in row.items():
                    if isinstance(value, dict) and names.get(value.get('name')) in requested:
                        name = names[value['name']]
                        declarations.append(dict(name=name, kind=kind,
                            metadata={key: item for key, item in value.items() if key not in ('value', 'body')},
                            declaration_sha256=hashlib.sha256(line).hexdigest()))
    if {row['name'] for row in declarations} != requested:
        raise ValueError('Requested proof slot absent from ' + str(path))
    return dict(export=path.name, export_sha256=digest.hexdigest(), declarations=declarations)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('exports', nargs='+', type=Path)
    parser.add_argument('--name', action='append', required=True)
    args = parser.parse_args()
    print(json.dumps([inspect(path, set(args.name)) for path in args.exports], indent=2))
