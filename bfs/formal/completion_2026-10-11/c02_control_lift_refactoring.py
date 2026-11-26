"""Only the two reviewed generic-lift substitutions may change runtime bodies."""
import hashlib
import re

def normalize(before,after,review,module):
    assert module=='WordHashCommonBackendRAMUnlinkRounds'
    record=review['generic_lift_refactoring']
    assert record['first_attempt']==978 and record['generic_equivalence_theorems']==[
        'DynamicLexBFS.WordHashCommonBackendRAMControlLift.pack_original',
        'DynamicLexBFS.WordHashCommonBackendRAMControlLift.nested_original']
    for name,entry in record['definitions'].items():
        assert name in ['descentStep','unwindStep']
        pattern=r'^def '+name+r'\b.*?(?=^def |^theorem |^attribute |^section|^end |\Z)'
        old=re.findall(pattern,before,re.M|re.S)
        new=re.findall(pattern,after,re.M|re.S)
        assert len(old)==len(new)==1 and new[0]==entry['new']
        assert hashlib.sha256(entry['old'].encode()).hexdigest()==entry['old_sha256']
        assert hashlib.sha256(entry['new'].encode()).hexdigest()==entry['new_sha256']
        assert old[0] in [entry['old'],entry['new']]
        before=before.replace(old[0],entry['new'],1)
    return before
