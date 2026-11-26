"""Normalize the two explicit parser repairs; operation tokens/names are fixed."""
import re

def normalize(text,review,module):
    if module=='WordHashCommonBackendRAMWordCapture':
        record=review['reserved_identifier_986']
        assert record['attempt']==986 and record['name_preserving_quote_only']
        assert record['old']=='prefix' and record['new']=='«prefix»'
        return re.sub(r'(?<![A-Za-z0-9_«])prefix(?![A-Za-z0-9_»])','«prefix»',text)
    if module!='WordHashCommonBackendRAMOutputMachine':
        return text
    record=review['reviewed_parenthesization_984']
    assert record['attempt']==984 and record['only_groups_the_existing_record_RHS']
    old='frame:=put state.output.frame field\n      (WordHashCommonCode.bitAnd (get state.output.frame field) state.output.mask)}}'
    new='frame:=(put state.output.frame field\n      (WordHashCommonCode.bitAnd (get state.output.frame field) state.output.mask))}}'
    assert record['old']==old and record['new']==new and not record['limits_changed']
    assert text.count(old)+text.count(new)==1
    return text.replace(old,new)
