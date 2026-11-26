"""Exact, proof-only def-to-theorem correction; no general freeze exemption."""
import hashlib
import re


def normalize(before, after, review, original_review):
    correction = review['proof_only_classification']
    assert correction['attempt'] == 856
    assert correction['no_runtime_type_body_or_bound_change']
    assert hashlib.sha256(original_review).hexdigest() == correction['original_review_sha256']
    old = correction['original_definition']
    assert old.startswith('def preparedValid ') and old.count(':=') == 1
    new = old.replace('def preparedValid ', 'theorem preparedValid ', 1)
    pattern = r'^(?:def|theorem) preparedValid\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)'
    previous = re.findall(pattern, before, re.M | re.S)
    following = re.findall(pattern, after, re.M | re.S)
    assert previous in [[old], [new]] and following == [new]
    return before.replace(old, new, 1)


def normalize_frame_parentheses(before, after, review, original_review):
    correction = review['reviewed_raw_parentheses']
    assert correction['attempt'] == 858 and correction['same_intended_run_expression']
    assert hashlib.sha256(original_review).hexdigest() == correction['original_review_sha256']
    pattern = r'^def raw\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)'
    previous = re.findall(pattern, before, re.M | re.S)
    following = re.findall(pattern, after, re.M | re.S)
    assert len(previous) == len(following) == 1
    old = correction['original_definition']
    assert old.count('core:=WordHashCommonPrimitive.run\n') == 1 and old.count('state.val.core}\n') == 1
    new = old.replace('core:=WordHashCommonPrimitive.run\n', 'core:=(WordHashCommonPrimitive.run\n', 1).replace('state.val.core}\n', 'state.val.core)}\n', 1)
    assert previous in [[old], [new]] and following == [new]
    return before.replace(old, new, 1)
