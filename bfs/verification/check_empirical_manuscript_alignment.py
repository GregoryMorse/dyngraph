"""Bind the LexBFS numerical evidence paragraph to its current run."""

import argparse
import hashlib
import json
from zipfile import ZipFile

import check_current_claim_environments as environments
from check_current_manuscript_alignment import ROOT, archive_pair


PREVIOUS = 'bfs_paper/dynlexbfs-arxiv-source-slice-verified-2026-11-25.zip'
CURRENT = 'bfs_paper/dynlexbfs-arxiv-source-empirical-2026-11-25.zip'
LIVE = 'bfs_paper/dynlexbfs.tex'
OUT = ROOT / 'bfs/verification/current_manuscript_alignment_empirical_20261125.json'
CROSSWALK = ROOT / 'bfs/verification/current_claim_environments_empirical_20261125.json'
DATA = ROOT / 'bfs/verification/fringe_214'


def tex_count(n):
    return f'{n:,}'.replace(',', '{,}')


def revised_tex(before):
    summary = json.loads((DATA / 'SUMMARY.json').read_bytes())
    ratios = json.loads((DATA / 'RATIOS.json').read_bytes())['configurations'][0]
    if ratios['config'] != 'ALL' or ratios['calls'] != summary['fringe_calls']:
        raise ValueError('fringe call totals disagree')
    old_adapter = ('\\paragraph{Direct Lean--Python comparison.}\n'
                   'The cross-language test covers all $94{,}184$ updates in the\n')
    new_adapter = ('\\paragraph{Earlier Lean--Python comparison.}\n'
                   'The earlier cross-language test covered all $94{,}184$ updates in the\n')
    if before.count(old_adapter) != 1:
        raise ValueError('earlier adapter paragraph differs')
    before = before.replace(old_adapter, new_adapter)
    first = before.index('An additional untimed replay line-traces')
    last = before.index('\\paragraph{Detected defects.}', first)
    total = tex_count(summary['operations'])
    calls = tex_count(summary['fringe_calls'])
    path_calls = [item['fringe_calls'] for item in summary['configs']
                  if item['config'] == 'adversarial-path-n2000']
    if path_calls != [400]:
        raise ValueError('unexpected fixed-path workload')
    visit = max(item['max_visit_ratio'] for item in summary['configs'])
    primitives = max(item['max_primitive_ratio'] for item in summary['configs'])
    paragraph = (
        'An untimed replay traces the Python \\texttt{fringe\\_at} routine and its\n'
        f'nested functions across all ${total}$ recorded updates. These span twelve\n'
        'configurations at $n=100,300,1000$ and ten repeats of the same\n'
        'path-shortcut workload at $n=2000$. All\n'
        f'${calls}$ fringe calls satisfy the structural visit bound $s+2e_{{>T}}$\n'
        'and the selected-primitive bound $12s+10e_{>T}$. The largest observed\n'
        f'ratios to $s+e_{{>T}}$ are ${visit:.3f}$ and ${primitives:.3f}$, respectively.\n'
        'The supplement includes the per-call records, counter definitions and\n'
        'a scatter plot. Dividing the selected-primitive count by\n'
        f'$16s+8e_{{>T}}$ gives per-call minimum, median and maximum ${ratios["minimum"]:.6f}$,\n'
        f'${ratios["median"]:.6f}$ and ${ratios["maximum"]:.6f}$. The supplement also reports\n'
        'the three statistics for each configuration. The Python tracer and the\n'
        'Lean charge use different primitive operations, so the ratios describe\n'
        'the recorded Python calls. The timings and runtime tables below use the\n'
        'unchanged benchmark records.\n\n'
    )
    return before[:first] + paragraph + before[last:]


def render():
    entry, before, after = archive_pair(PREVIOUS, CURRENT, 'dynlexbfs.tex', LIVE)
    if revised_tex(before) != after or entry['changed_members'] != ['dynlexbfs.tex']:
        raise ValueError('unexpected empirical manuscript or source ZIP change')
    if not all(item['byte_identical'] for item in entry['math_environments'].values()):
        raise ValueError('a mathematical environment changed')
    reports = ['SUMMARY.json', 'RATIOS.json', 'COUNTS.csv.gz']
    return {
        'status': 'empirical_manuscript_matches_current_fringe_records',
        'lexbfs': entry,
        'fringe_evidence': {name: hashlib.sha256((DATA / name).read_bytes()).hexdigest()
                            for name in reports},
        'unchanged_benchmark_table_members': 5,
        'mathematical_source_changed': False,
        'scope': 'Exact current LexBFS TeX versus the previous ZIP and current empirical evidence',
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--check', action='store_true')
    mode.add_argument('--prepare-tex', action='store_true')
    args = parser.parse_args()
    if args.prepare_tex:
        with ZipFile(ROOT / PREVIOUS) as archive:
            original = archive.read('dynlexbfs.tex').decode('utf-8')
        newline = '\r\n' if '\r\n' in original else '\n'
        current = original.replace('\r\n', '\n')
        if (ROOT / LIVE).read_text(encoding='utf-8') != current:
            raise ValueError('live manuscript has changes outside the preceding proof-aligned ZIP')
        (ROOT / LIVE).write_text(revised_tex(current), encoding='utf-8', newline=newline)
        return
    environments.PAPERS['LEX'] = (LIVE, CURRENT, 'dynlexbfs.tex')
    environments.PAPERS['BFS'] = (
        'bfs_paper/arxiv_2604_12370_revision/dynamicbfs.tex',
        'bfs_paper/arxiv_2604_12370_revision/dynamicbfs-arxiv-v2-source-citation-2026-11-25.zip',
        'dynamicbfs.tex',
    )
    for target, report in ((OUT, render()), (CROSSWALK, environments.render())):
        encoded = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
        if args.check:
            if target.read_text(encoding='utf-8') != encoded:
                raise SystemExit(f'stale manuscript receipt: {target.name}')
        else:
            target.write_text(encoded, encoding='utf-8', newline='\n')
    print('current fringe paragraph and unchanged mathematical environments: checked')


if __name__ == '__main__':
    main()
