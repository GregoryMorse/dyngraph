"""Allow only reviewed token-identical indentation repair of three unchecked records."""
import hashlib
import re


def definitions(text):
    return {re.match(r'def ([A-Za-z0-9_]+)',value).group(1):value
        for value in re.findall(r'^def .*?(?=^def |^theorem |^attribute |^section|^end |\Z)',text,re.M|re.S)}


def tokens(text):
    assert '"' not in text and '--' not in text and '/-' not in text
    return re.findall(r'\w+|[^\w\s]',text)


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def normalize(before,after,review,module):
    repair=review['reviewed_record_indentation_repair']
    assert repair['attempt']==914 and repair['baseline_attempt']==912
    assert repair['only_whitespace_tokens_unchanged'] and repair['no_theorem_header_or_bound_change']
    assert not review['limits_changed'] and not review['whole_paper_verified']
    old,new=definitions(before),definitions(after)
    for name,row in repair['modules'][module].items():
        assert sha(old[name]) in [row['before_sha256'],row['after_sha256']]
        assert sha(new[name])==row['after_sha256']
        assert tokens(old[name])==tokens(new[name])
        assert sha('\n'.join(tokens(old[name])))==row['tokens_sha256']
        assert before.count(old[name])==1
        before=before.replace(old[name],new[name],1)
    return before
