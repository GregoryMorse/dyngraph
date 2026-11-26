"""Strict source normalization for the reviewed original batch recurrence."""
import re


def normalize(source, review):
    assert review['reviewed_factorization_attempt'] == 871 and review['baseline_attempt'] == 868
    assert review['new_statements'] == 33 and not review['limits_changed'] and not review['whole_paper_verified']
    data = review['factorization']
    assert data['module'] == 'WordHashCommonBackendCPUOwnedBatch'
    retired = review.get('retired_uncompiled_specializations', [])
    assert retired in [[], ['run_succ', 'run_unique']]
    definitions = re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)', source, re.M | re.S)
    factored = any(d.startswith('def loopRun ') for d in definitions)
    for name, pair in data['definitions'].items():
        found = [d for d in definitions if d.startswith('def ' + name + ' ')]
        assert found == [pair['after' if factored else 'before']], name
        if factored:
            source = source.replace(pair['after'], pair['before'], 1)
    for name, definition in data['helpers'].items():
        found = [d for d in definitions if d.startswith('def ' + name + ' ')]
        assert found == ([definition] if factored else []), name
        if factored:
            source = source.replace(definition, '', 1)
    for name, header in data['added_theorem_headers'].items():
        found = re.findall(r'^theorem ' + name + r'\b.*?(?=\s*:=\s*(?:by|rfl)\b)', source, re.M | re.S)
        if name in retired:
            assert found in [[], [header]], name
        else:
            assert found == ([header] if factored else []), name
        if found:
            source, count = re.subn(r'^theorem ' + name + r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)', '', source, count=1, flags=re.M | re.S)
            assert count == 1
    return source
