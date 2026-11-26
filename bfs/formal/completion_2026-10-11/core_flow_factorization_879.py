"""Exact factoring of concrete caller control flow through generic equations."""
import re


def normalize(source, review, module):
    assert review['reviewed_flow_factorization_attempt'] == 879
    assert review['new_statements'] == (41 if review.get('scheduled_after_proof_attempt') == 880 else 40) and not review['limits_changed']
    assert review['reviewed_module_additions']['WordHashCommonBackendCPUFlow'] == 879
    definitions = re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)', source, re.M | re.S)
    for name, pair in review['flow_factorization'][module].items():
        found = [d for d in definitions if d.startswith('def ' + name + ' ')]
        assert found in [[pair['before']], [pair['after']]], (module, name)
        if found == [pair['after']]:
            source = source.replace(pair['after'], pair['before'], 1)
    return source
