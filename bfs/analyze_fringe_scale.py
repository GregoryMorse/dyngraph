"""Describe measured Python fringe counts relative to 16s+8e.

This denominator belongs to a different normalized Lean primitive model.
The resulting ratios are descriptive; they do not test the tightness of
the Lean theorem or prove a Python runtime bound. No timings are rerun.
"""
from pathlib import Path
import argparse
import csv
import gzip
import hashlib
import json
import statistics


def read_counts(folder):
    path = folder / 'COUNTS.csv'
    if path.is_file():
        with path.open(newline='', encoding='utf-8') as stream:
            return path, list(csv.DictReader(stream))
    path = path.with_suffix('.csv.gz')
    with gzip.open(path, 'rt', newline='', encoding='utf-8') as stream:
        return path, list(csv.DictReader(stream))


def analyze(folder):
    summary_path = folder / 'SUMMARY.json'
    summary = json.loads(summary_path.read_text())
    assert summary['status'] == 'complete'
    counts_path, rows = read_counts(folder)
    assert len(rows) == summary['fringe_calls']
    assert len({(r['config'], r['seed'], r['update']) for r in rows}) == len(rows)
    configs = [c['config'] for c in summary['configs']]
    assert set(configs) == {r['config'] for r in rows}
    sources = [summary_path, counts_path, Path(__file__)]
    for item in summary['configs']:
        config = item['config']
        source = folder / (config + '.json.gz')
        current = [r for r in rows if r['config'] == config]
        assert len(current) == item['fringe_calls']
        assert max(int(r['visits']) / (int(r['s']) + int(r['e'])) for r in current) == item['max_visit_ratio']
        assert max(float(r['ratio']) for r in current) == item['max_primitive_ratio']
        if source.is_file():
            sources.append(source)
            values = json.loads(gzip.decompress(source.read_bytes()))
            assert len(current) == len(values)
            assert all(all(a[k] == str(v) for k, v in b.items()) for a, b in zip(current, values))
    result = []
    for name in ['ALL'] + configs:
        selected = [r for r in rows if name == 'ALL' or r['config'] == name]
        ratios = []
        for r in selected:
            s, e = int(r['s']), int(r['e'])
            measured = int(r['primitives'])
            assert 16*s + 8*e > 0
            # Check the recorded selected-primitives formula independently
            # from its displayed ratio. Allocations are a separate column.
            keys = summary['counter_sites']
            assert measured == sum(int(r[k]) for k in keys) + int(r['group_write']) + 2*int(r['member_append'])
            assert int(r['visits']) <= s + 2*e
            assert measured <= 12*s + 10*e
            ratios.append(measured / (16*s + 8*e))
        result.append(dict(config=name, calls=len(selected), minimum=min(ratios),
                           median=statistics.median(ratios), maximum=max(ratios)))
    adversarial = [item for item in summary['configs']
                   if item['config'].startswith('adversarial-path-')]
    sampling = 'Adversarial shortcut updates alternate on a fixed path.'
    if adversarial:
        sampling = (f"The {adversarial[0]['fringe_calls']:,} adversarial fringe calls "
                    'alternate a shortcut on a fixed path. Repeat identifiers '
                    'distinguish runs of that same graph.')
    report = dict(status='complete',
        numerator='Selected primitive operations traced in the ORIGINAL Python lex_cert.fringe_at.',
        denominator='16*s+8*e, the bound for the separate normalized Lean fringe charge.',
        median='Unweighted median of per-call ratios; even samples use the mean of the central pair.',
        interpretation='Descriptive cross-model normalization, not theorem tightness or expected runtime.',
        exclusions='The numerator counts selected Python primitives only. Container allocations are reported separately and excluded from it; these ratios are not latency measurements.',
        adversarial_sampling=sampling,
        source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        configurations=result)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory', type=Path)
    ap.add_argument('--check', action='store_true')
    args = ap.parse_args()
    folder = args.directory
    report = analyze(folder)
    result = report['configurations']
    if args.check:
        assert report == json.loads((folder / 'RATIOS.json').read_bytes())
        print(f"PASS: {result[0]['calls']:,} fringe records and all per-configuration ratios.")
        return
    (folder / 'RATIOS.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    with (folder / 'RATIOS.csv').open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=list(result[0]))
        writer.writeheader()
        writer.writerows(result)
    text = ['# Measured Python fringe counts / (16s+8e)', '',
            report['numerator'], '', report['denominator'], '',
            report['interpretation'], '', report['median'], '',
            report['exclusions'], '',
            '| Configuration | Calls | Min | Median | Max |',
            '|---|---:|---:|---:|---:|']
    text.extend(f"| {r['config']} | {r['calls']:,} | {r['minimum']:.6f} | {r['median']:.6f} | {r['maximum']:.6f} |"
                for r in result)
    text += ['', 'The source records, counter formulas and compressed per-configuration records were',
             'checked before computing these summaries. No production code, original timing',
             f"record, or runtime table was changed. All {result[0]['calls']:,} denominators are positive.",
             '', report['adversarial_sampling'], '']
    (folder / 'RATIOS.md').write_text('\n'.join(text), encoding='utf-8')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
