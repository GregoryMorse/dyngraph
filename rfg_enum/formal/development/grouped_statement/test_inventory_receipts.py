"""Cheap negative receipt tests; no Lean/compiler launches or source mutations."""
import argparse
import copy
from pathlib import Path
from validate_inventory_receipts import read_payload, validate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--formal', type=Path, required=True)
args = parser.parse_args()
formal = args.formal.resolve()
baseline = read_payload()
validate(formal, baseline)

def failure(payload): payload['comparison']['commands'][-1]['exit_code'] = 1
def omitted_constraint(payload): payload['constraints'].pop(next(iter(payload['constraints'])))
def extra_axiom(payload): payload['config']['permitted_axioms'].append('sorryAx')
def omitted_numerator(payload): payload['config']['theorem_names'].remove('ReducibleFlow.Statement.inventory_endpoint_numerator_exact')
def stale_source(payload): payload['comparison']['sources']['InventoryChallenge.lean'] = '0'*64
def oversized(payload): payload['build']['lines'] = 1001
def whole_paper(payload): payload['comparison']['whole_paper_complete'] = True
def count_oracle(payload): payload['audit']['no_graph_count_oracles_in_arithmetic_closure'] = False
def wrong_domain(payload): payload['audit']['standard_finite_sum_domains_are_arithmetic'] = False
def runtime_overclaim(payload): payload['audit']['new_executable_algorithm_claim'] = True
def missing_nanoda(payload): payload['comparison']['protected_comparator'].pop('external_kernels')
def missing_acceptance(payload): payload['replay'] = 'Your solution is okay!'

mutations = [failure, omitted_constraint, extra_axiom, omitted_numerator, stale_source, oversized,
             whole_paper, count_oracle, wrong_domain, runtime_overclaim, missing_nanoda, missing_acceptance]
for mutate in mutations:
    changed = copy.deepcopy(baseline)
    mutate(changed)
    try:
        validate(formal, changed)
    except (AssertionError, KeyError, ValueError):
        continue
    raise AssertionError('Accepted invalid receipt: '+mutate.__name__)
print('PASS: exact inventory receipt and all %d negative controls.' % len(mutations))
