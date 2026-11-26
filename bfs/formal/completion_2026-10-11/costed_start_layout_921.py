"""Exact token-preserving repair of the previously unchecked raw record."""
from constructed_start_layout_914 import definitions,tokens,sha


def normalize(before,after,review,module):
    repair=review['reviewed_record_indentation_repair']
    assert repair['attempt']==921 and repair['baseline_attempt']==916
    assert module=='WordHashCommonBackendCPUCostedStart'
    assert repair['only_whitespace_tokens_unchanged'] and repair['no_theorem_header_or_bound_change']
    assert not review['limits_changed'] and not review['whole_paper_verified']
    old,new=definitions(before),definitions(after)
    row=repair['modules'][module]['raw']
    assert sha(old['raw']) in [row['before_sha256'],row['after_sha256']]
    assert sha(new['raw'])==row['after_sha256']
    assert tokens(old['raw'])==tokens(new['raw'])
    assert sha('\n'.join(tokens(old['raw'])))==row['tokens_sha256']
    assert before.count(old['raw'])==1
    return before.replace(old['raw'],new['raw'],1)
