"""Check OEIS product notation and independently evaluate the two DAG sums.

This is a finite regression test, not a replacement for the all-order Lean
proofs. It enumerates labeled DAGs via all topological orders through n=5,
then evaluates the displayed ordered-component formula using exact fractions.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from rfg_enum import core

proposals = {row['key']: row for row in core.OEIS_PROPOSALS}
assert core.oeis_catalogue_issues() == []
for row in proposals.values():
    for formula in row.get('formula', []):
        assert 'product_{' not in formula and 'sum_{' not in formula, row['key']

some_key = 'labeled_reducible_digraphs_some'
every_key = 'labeled_reducible_digraphs_every'
assert proposals[some_key]['formula'] == proposals[every_key]['formula']
formula = proposals[some_key]['formula'][0]
assert 'Product_{i not in src(H)} (m_i*W(m_i))' in formula
assert 'Product_{(i,j) in E(H)} (2^m_i-1)' in formula
assert set(row['key'] for row in proposals.values() if not row.get('oeis_id')) == {
    'labeled_strong_two_valid_headers', 'unlabeled_reducible_digraphs_every',
    'unlabeled_reducible_digraphs_some_loops', 'unlabeled_reducible_digraphs_every_loops',
    'unlabeled_strong_all_valid', 'unlabeled_strong_uee'}
selfcores = proposals['labeled_reducible_selfcores']
assert selfcores['oeis_id'] == 'A399853' and selfcores['offset'] == 2
assert selfcores['nterms'] == selfcores['bterms'] == 14
assert core._oeis_data_terms(selfcores)[0][-1] == '20021058329693196613572413341715611163397556'
for row in proposals.values():
    if row.get('program_family') == 'unlabeled_reducible_elections':
        text = ' '.join(row['comments']).lower()
        assert not any(word in text for word in ('native scan', 'frontier', 'workstation', 'machine-verified', 'seconds'))
        assert 'Save the five linked Python files' in core.oeis_program_text(row['key'])
        assert len(core._proposal_refs(row)[1]) == 5


def compositions(n, k):
    if k == 1:
        yield (n,)
        return
    for first in range(1, n-k+2):
        for rest in compositions(n-first, k-1):
            yield (first,) + rest


def dag_signatures(k):
    # Every DAG admits a topological ordering. The set removes duplicates
    # caused by a DAG admitting several such orderings.
    graphs = set()
    for order in permutations(range(k)):
        edges = [(order[i], order[j]) for i in range(k) for j in range(i+1, k)]
        masks = [1 << (i*k+j) for i, j in edges]
        for subset in range(1 << len(edges)):
            graphs.add(sum(mask for bit, mask in enumerate(masks) if subset >> bit & 1))
    assert len(graphs) == (1, 3, 25, 543, 29281)[k-1]
    signatures = Counter()
    for graph in graphs:
        sources = tuple(not any(graph >> (i*k+j) & 1 for i in range(k)) for j in range(k))
        outdegrees = tuple(sum(graph >> (i*k+j) & 1 for j in range(k)) for i in range(k))
        signatures[sources, outdegrees] += 1
    return signatures


limit = 5
dag_tables = {k: dag_signatures(k) for k in range(1, limit+1)}
fixed_header = proposals['labeled_reducible_strong']['fn']
expected_prefixes = {'some': [1, 4, 60, 3008, 449440],
                     'every': [1, 4, 54, 1916, 155840]}
for mode, key, source_key in (
    ('some', some_key, 'labeled_strong_some_valid_header'),
    ('every', every_key, 'labeled_strong_all_valid_headers')):
    valid_source = proposals[source_key]['fn']
    found = []
    for n in range(1, limit+1):
        value = Fraction(0)
        for k in range(1, n+1):
            for sizes in compositions(n, k):
                multinomial = factorial(n) // prod(factorial(size) for size in sizes)
                subtotal = 0
                for (sources, outdegrees), multiplicity in dag_tables[k].items():
                    cells = prod(valid_source(size) if sources[i] else size*fixed_header(size)
                                 for i, size in enumerate(sizes))
                    cross_edges = prod((2**size-1)**outdegrees[i] for i, size in enumerate(sizes))
                    subtotal += multiplicity*cells*cross_edges
                value += Fraction(multinomial*subtotal, factorial(k))
        assert value.denominator == 1
        assert value == proposals[key]['fn'](n), (mode, n, value)
        found.append(int(value))
    assert found == expected_prefixes[mode]
    print('PASS independent DAG-composition formula', mode, found)

saved = proposals[every_key]['formula']
try:
    proposals[every_key]['formula'] = [saved[0].replace('Product_{', 'product_{', 1)]
    assert any('lowercase sum/product' in issue for issue in core.oeis_catalogue_issues())
finally:
    proposals[every_key]['formula'] = saved
print('PASS all 37 catalogue FORMULA fields use Sum/Product notation; lowercase regression rejected.')
