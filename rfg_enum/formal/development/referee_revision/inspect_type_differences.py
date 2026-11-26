"""Read-only differences between current source/native binder receipts."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def main():
    differences = []
    for subject in ('rooted', 'structure', 'arithmetic'):
        source = json.loads((ROOT / ('referee_' + subject + '_challenge_types.json')).read_text())
        native = json.loads((ROOT / ('referee_' + subject + '_native_types.json')).read_text())
        first = {row['name']: row for row in source['declarations']}
        second = {row['name']: row for row in native['declarations']}
        for name in sorted(first.keys() | second.keys()):
            for field in ('canonical_type', 'universe_parameters'):
                if first.get(name, {}).get(field) != second.get(name, {}).get(field):
                    a, b = first.get(name, {}).get(field), second.get(name, {}).get(field)
                    if isinstance(a,str) and isinstance(b,str):
                        offset=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),min(len(a),len(b)))
                        details=dict(offset=offset,source_length=len(a),native_length=len(b),
                            source=a[max(0,offset-100):offset+300],native=b[max(0,offset-100):offset+300])
                    else:
                        details=dict(source=a,native=b)
                    differences.append(dict(subject=subject, name=name, field=field,
                        **details))
    print(json.dumps(differences, indent=2))


if __name__ == '__main__':
    main()
