"""Exact generic batch extraction, followed by the earlier freeze comparison."""
import re
from core_batch_factorization_871 import normalize as normalize_871


def normalize_unused_binder(source, review):
    change = review['reviewed_unused_binder_876']
    assert change['module'] == 'WordHashCommonBackendCPUFiniteBatch' and change['alpha_only']
    assert change['before'] == '(checkCorrect : ∀ state (valid : P state) input physical,relation state input physical→'
    assert change['after'] == change['before'].replace('(valid : P state)', '(_valid : P state)')
    assert source.count(change['before']) + source.count(change['after']) == 1
    return source.replace(change['before'], change['after'])


def normalize(source, review):
    assert review['reviewed_generic_extraction_attempt'] == 875
    expected = 41 if review.get('scheduled_after_proof_attempt') == 880 else (40 if review.get('reviewed_flow_factorization_attempt') == 879 else (37 if review.get('retired_uncompiled_specializations') else 39))
    assert review['new_statements'] == expected
    additions = {'WordHashCommonBackendCPUFiniteBatch': 875}
    if review.get('reviewed_flow_factorization_attempt') == 879:
        additions['WordHashCommonBackendCPUFlow'] = 879
    if review.get('scheduled_after_proof_attempt') == 880:
        additions['WordHashCommonBackendCPUOwnedScheduledAfter'] = 880
    assert review['reviewed_module_additions'] == additions
    definitions = re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)', source, re.M | re.S)
    for name, pair in review['extraction']['definitions'].items():
        found = [d for d in definitions if d.startswith('def ' + name + ' ')]
        assert found in [[], [pair['before']], [pair['after']]], name
        if found == [pair['after']]:
            source = source.replace(pair['after'], pair['before'], 1)
    # Project only the earlier declaration-freeze comparison. The actual
    # manifest and type/allowed-axiom audits include every current declaration.
    earlier = dict(review, new_statements=33)
    return normalize_871(source, earlier)
